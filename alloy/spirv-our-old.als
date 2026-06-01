// Copyright (c) 2017-2019 Khronos Group. This work is licensed under a
// Creative Commons Attribution 4.0 International License; see
// http://creativecommons.org/licenses/by/4.0/

// Vulkan + SPIR-V Memory Model

// Inspired by: Wickerson et al, Automatically Comparing Memory Consistency Models, POPL`17
// https://johnwickerson.github.io/papers/memalloy.pdf
// https://github.com/johnwickerson/memalloy

open util/relation

pred is_acyclic[r : E -> E] {
  acyclic[r, E]
}

pred strict_partial_order[r : E -> E] {
  is_acyclic[r]
  transitive[r]
}

pred is_equivalence[r : E -> E, s : set E] {
  equivalence[r,s]
  r in s->s
}

// stor = "set to relation", (s,s) for all s in E
// lift a set to a relation (the [_] operator in Herd)
fun stor[s : set E] : E -> E {
  s <: iden
}

// a chain of two or more hops through a relation
fun twoplus[r : E -> E] : E -> E {
  r.^r
}

// reduce a transitive relation to those immediately related
fun imm[r : E -> E] : E -> E{
  r - (r.^r)
}

// reflexive closure (the ?-operator in Herd)
fun rc[r : E -> E] : E -> E {
  r + (E <: iden)
}

// Relation-And-Inverse
fun rai[r : E -> E] : E -> E {
  r + ~r
}

// An "event" (instruction)
sig E {}

// An execution
sig Exec {
  EV : set E, // everything
  W, R, F : set E, // write, read, fence
  A, ACQ, REL: set E, // atomic, acquire, release
  SC0, SC1, SC2, SC3 : set E, // storage classes 0, 1, 2, and 3
  SEMSC0, SEMSC1, SEMSC2, SEMSC3 : set E, // storage class semantics 0, 1, 2, and 3
  SEMSC01, SEMSC02, SEMSC03, SEMSC12, SEMSC13, SEMSC23 : set E, // storage class semantics 01, 02, 03, 12, 13, and 23
  SEMSC012, SEMSC013, SEMSC023, SEMSC123, SEMSC0123 : set E, // storage class semantics 012, 013, 023, 123, and 0123
  SCOPESG, SCOPEWG, SCOPEQF, SCOPEDEV : set E, // subgroup/workgroup/queuefamily/device scopes
  CBAR : set E, // control barrier
  RFINIT : set E, // reads that read-from the initial value
  AV, VIS : set E, // per-instruction availability/visibility operations
  SEMAV, SEMVIS : set E, // memory semantics for availability/visibility operations
  AVDEVICE, VISDEVICE : set E, // availability/visibility op to device domain
  NONPRIV : set E, // non-private (participates in inter-thread ordering) vs private

  // relations statically defined by a "program"
  sthd : E->E, // same thread
  immpo: E->E, // program order, only immediate neighbors
  pgmsloc : E->E, // same location specified in program source (see also sloc)
  ssg : E->E, // same subgroup
  swg : E->E, // same workgroup
  sqf : E->E, // same queuefamily
  ssw : E->E, // system-synchronizes-with
  scbarinst : E->E, // same control barrier dynamic instance
  pgmsref : E->E, // same reference specified in program source (see also sref)
  chains : E->E, // What availability/visibility chains are supported based on device state.
                 // chains is either EV->EV (if chains are supported) or stor[EV] (if not)

  // derived static relations
  po : E->E, // program order (^immpo)
  posctosem : E->E, // program order & (SC->SEM)
  posemtosc : E->E, // program order & (SEM->SC)
  inscope : E->E, // are a,b in each other's memory scope instance
  mutordatom : E->E, // mututally ordered atomics (same loc, inscope)
  sloc : E->E, // same location (roughly, transitive closure of pgmsloc)
  sref : E->E, // same reference (roughly, transitive closure of pgmsref + stor[R+W])

  // dynamic relations established at runtime
  rf : E->E, // reads-from
  co : E->E, // coherence order
  asmo: E->E, // A's scoped modification order
  rs : E->E, // release sequence
  hypors : E->E, // hypothetical release sequence
  fr, sfr: E->E, // from-read
  sw: E->E, // synchronizes-with
  obs0, obs1, obs2, obs3: E->E,
  ithbsemsc0, ithbsemsc1, ithbsemsc2, ithbsemsc3 : E->E,
  ithbsemsc01, ithbsemsc02, ithbsemsc03, ithbsemsc12, ithbsemsc13, ithbsemsc23 : E->E,
  ithbsemsc012, ithbsemsc013, ithbsemsc023, ithbsemsc123, ithbsemsc0123 : E->E,
  hb: E->E, // happens-before
  schb, hbsc, schbsc, schbsca: E->E, // happens-before restricted by storage class
  avsg0, avsg1, avsg2, avsg3: E->E, // chain of instructions producing subgroup availability
  avwg0, avwg1, avwg2, avwg3: E->E, // chain of instructions producing workgroup availability
  avqf0, avqf1, avqf2, avqf3: E->E, // chain of instructions producing queue family availability
  avdv0, avdv1, avdv2, avdv3: E->E, // chain of instructions producing shader availability
  vissg0, vissg1, vissg2, vissg3: E->E, // chain of instructions producing subgroup visibility
  viswg0, viswg1, viswg2, viswg3: E->E, // chain of instructions producing workgroup visibility
  visqf0, visqf1, visqf2, visqf3: E->E, // chain of instructions producing queue family visibility
  visdv0, visdv1, visdv2, visdv3: E->E, // chain of instructions producing shader visibility
  locord: E->E, // location-ordered
  dr: E->E, // data-race
  visto: E->E, // visible-to
} {

  // reads, writes, fences, barriers, and av/vis ops are the entire set of events
  R+W+F+CBAR+AVDEVICE+VISDEVICE = EV

  // memory accesses are disjoint from barriers
  // NOTE: Some CBARs are fences
  no ((R+W)&(F+CBAR))

  // program order is a subset of same-thread
  po in sthd

  // immpo is only "immediate" program order links, to reduce noise when visualizing
  // and to make it easier to specify. po is its transitive closure
  po = ^immpo

  // program order is a strict partial order
  strict_partial_order[po]
  // po relates everything in a thread
  (sthd - iden) = rai[po]

  // sthd is an equivalence relation
  is_equivalence[sthd, EV]

  // sloc is the transitive closure of all slocs specified in pgmsloc (and its
  // inverse) and add the identity over R+W
  sloc = ^(rai[pgmsloc]) + stor[R+W]
  // sloc is an equivalence relation over R+W
  is_equivalence[sloc, R+W]

  // sref is the transitive closure of all srefs specified in pgmsref (and its
  // inverse) and add the identity over R+W
  sref = ^(rai[pgmsref]) + stor[R+W]

  // same thread is a subset of same subgroup which is a subset of same workgroup
  sthd in ssg
  ssg in swg
  swg in sqf

  // same subgroup/workgroup/queuefamily are equivalence relationships
  is_equivalence[ssg, EV]
  is_equivalence[swg, EV]
  is_equivalence[sqf, EV]

  // reads-from maps writes to reads (that don't read-from init)
  // at the same location.
  rf in (W->(R-RFINIT)) & (sloc-iden)

  // reads-from is one-to-one
  rf . ~rf in iden

  // reads may read from the initial value
  RFINIT in R

  // All reads must read from some write or from init (the size of rf and
  // RFINIT must equal the size of R)
  #(rf + (stor[RFINIT])) = #R

  // RMW atomics in A
  (R&W) in A

  // Atomics are reads and writes, not fences
  A in R+W

  // acquire can be used on atomic reads or fences
  ACQ in ((R&A)+F)

  // releases can be used on atomic writes or fences
  REL in ((W&A)+F)

  // Fences must release or acquire
  F in (ACQ+REL)

  // Only writes/reads can have explicit availability/visibility ops, respectively
  AV in W
  VIS in R

  // nonpriv is only meaningful for memory accesses
  NONPRIV in R+W

  // Atomic operations are always considered non-private
  A in NONPRIV

  // Atomic operations implicitly have availability/visibility operations
  (W&A) in AV
  (R&A) in VIS

  // availability/visibility semantics in REL/ACQ only, respectively
  SEMAV in REL
  SEMVIS in ACQ

  // AV/VISDEVICE are not reads/writes, don't have storage classes, etc. They are
  // special operation invoked outside of a shader.
  no (R+W+F+CBAR+AV+VIS+RFINIT+ACQ+REL+SC0+SC1+SC2+SC3+SEMSC0+SEMSC1+SEMSC2+SEMSC3)&(AVDEVICE+VISDEVICE)
  no AVDEVICE&VISDEVICE

  // scbarinst relates pairs of control barriers
  is_equivalence[scbarinst, CBAR]
  // no pair of the same control barrier instance can be in the same thread
  no scbarinst & rai[po]
  // can't have two cbars where one comes first in po in one thread and
  // second in po in another thread
  no (po.scbarinst.po & scbarinst)
  // the same instance of a control barrier must have same scope, acq/rel, semantics
  no scbarinst & (SCOPEDEV -> (EV-SCOPEDEV))
  no scbarinst & (SCOPEQF -> (EV-SCOPEQF))
  no scbarinst & (SCOPEWG -> (EV-SCOPEWG))
  no scbarinst & (SCOPESG -> (EV-SCOPESG))
  no scbarinst & (ACQ -> (EV-ACQ))
  no scbarinst & (REL -> (EV-REL))
  no scbarinst & (SEMSC0 -> (EV-SEMSC0))
  no scbarinst & (SEMSC1 -> (EV-SEMSC1))
  no scbarinst & (SEMSC2 -> (EV-SEMSC2))
  no scbarinst & (SEMSC3 -> (EV-SEMSC3))

  // There is a unique storage class for each memory access.
  SC0+SC1+SC2+SC3 = R+W
  no (SC0&(SC1+SC2+SC3))+(SC1&(SC2+SC3))+(SC2&SC3)

  // All acquire/release ops have one or more semantics storage classes
  ACQ+REL = SEMSC0+SEMSC1+SEMSC2+SEMSC3
  SEMSC01 = SEMSC0&SEMSC1
  SEMSC02 = SEMSC0&SEMSC2
  SEMSC03 = SEMSC0&SEMSC3
  SEMSC12 = SEMSC1&SEMSC2
  SEMSC13 = SEMSC1&SEMSC3
  SEMSC23 = SEMSC2&SEMSC3
  SEMSC012 = SEMSC01&SEMSC2
  SEMSC013 = SEMSC01&SEMSC3
  SEMSC023 = SEMSC02&SEMSC3
  SEMSC123 = SEMSC12&SEMSC3
  SEMSC0123 = SEMSC012&SEMSC3

  // All atomics and fences have a single scope
  A+F+CBAR in SCOPESG+SCOPEWG+SCOPEQF+SCOPEDEV
  no SCOPEQF&SCOPEDEV
  no SCOPEWG&SCOPEDEV
  no SCOPESG&SCOPEDEV
  no SCOPEWG&SCOPEQF
  no SCOPESG&SCOPEQF
  no SCOPESG&SCOPEWG

  // two ops are in scope with each other if they are both scope device or are
  // in the "same group" and have "group or greater" scope.
  inscope = (SCOPEDEV -> SCOPEDEV) +
            (sqf & ((SCOPEDEV+SCOPEQF) -> (SCOPEDEV+SCOPEQF))) +
            (swg & ((SCOPEDEV+SCOPEQF+SCOPEWG) -> (SCOPEDEV+SCOPEQF+SCOPEWG))) +
            (ssg & ((SCOPEDEV+SCOPEQF+SCOPEWG+SCOPESG) -> (SCOPEDEV+SCOPEQF+SCOPEWG+SCOPESG)))

  // mutually ordered atomics are to the same location and same reference and in scope
  mutordatom = (sloc & sref & (A -> A) & inscope) - iden

  posctosem = po & ((SC0 -> SEMSC0) + (SC1 -> SEMSC1) + (SC2 -> SEMSC2) + (SC3 -> SEMSC3))
  posemtosc = po & ((SEMSC0 -> SC0) + (SEMSC1 -> SC1) + (SEMSC2 -> SC2) + (SEMSC3 -> SC3))

  // A's scoped modification order:
  // - must be a strict partial order
  // - must relate all mutually ordered atomic writes at the same location
  strict_partial_order[co]
  rai[co] = (sloc & (W -> W)) - iden
  asmo = co & mutordatom

  // Release sequence starts with an atomic release followed by the reflexive
  // transitive closure of immediate asmo limited to RMWs. Leaving out C++'s
  // same-thread-atomic-write aspect of release sequences. hypors is the same
  // for "hypothetical release sequences" where the release happens in a fence
  // earlier in the same invocation.
  rs = (stor[REL&A]) . *((imm[asmo]) . (stor[R&W]))
  hypors = (stor[W&A]) . *((imm[asmo]) . (stor[R&W]))

  // synchronizes-with is similar to C++, with an additional case for fence->cbar->cbar->fence
  sw = inscope & (
       // atomic->atomic
       ((stor[REL&A]) . rs . (rf & mutordatom) . (stor[ACQ&A])) +
       // fence->atomic
       ((stor[REL&F]) . posemtosc . (stor[A&W]) . hypors . (rf & mutordatom) . (stor[ACQ&A])) +
       // atomic->fence
       ((stor[REL&A]) . rs . (rf & mutordatom) . (stor[A&R]) . posctosem . (stor[ACQ&F])) +
       // fence->fence
       ((stor[REL&F]) . posemtosc . (stor[A&W]) . hypors . (rf & mutordatom) . (stor[A&R]) . posctosem . (stor[ACQ&F])) +
       // fence->cbar->cbar->fence
       // (stor[CBAR]) terms are redundant because scbarinst is an equivalence relation on scbarinst,
       // but they make the sequence of instructions more clear.
       ((stor[REL&F]) . (rc[po]) . (stor[CBAR]) . (scbarinst & inscope - iden) . (stor[CBAR]) . (rc[po]) . (stor[ACQ&F])))

  obs0 = (SC0 -> SC0) & rf & mutordatom
  obs1 = (SC1 -> SC1) & rf & mutordatom
  obs2 = (SC2 -> SC2) & rf & mutordatom
  obs3 = (SC3 -> SC3) & rf & mutordatom

  // inter-thread-happens-before =
  //   system-synchronizes-with
  //   synchronizes-with where both sides have SC in semantics
  //   SC||SEMSC -> programorder -> release<SEMSC>
  //   acquire<SEMSC> -> programorder -> SC||SEMSC

  ithbsemsc0 = obs0 + ((rc[obs0]) . (^(ssw +
                 (stor[SEMSC0]).sw.(stor[SEMSC0]) +
                 (stor[(SC0&NONPRIV)+SEMSC0]).po.(stor[REL&SEMSC0]) +
                 (stor[ACQ&SEMSC0]).po.(stor[(SC0&NONPRIV)+SEMSC0]))))

  ithbsemsc1 = obs1 + ((rc[obs1]) . (^(ssw +
                 (stor[SEMSC1]).sw.(stor[SEMSC1]) +
                 (stor[(SC1&NONPRIV)+SEMSC1]).po.(stor[REL&SEMSC1]) +
                 (stor[ACQ&SEMSC1]).po.(stor[(SC1&NONPRIV)+SEMSC1]))))

  ithbsemsc2 = obs2 + ((rc[obs2]) . (^(ssw +
                 (stor[SEMSC2]).sw.(stor[SEMSC2]) +
                 (stor[(SC2&NONPRIV)+SEMSC2]).po.(stor[REL&SEMSC2]) +
                 (stor[ACQ&SEMSC2]).po.(stor[(SC2&NONPRIV)+SEMSC2]))))

  ithbsemsc3 = obs3 + ((rc[obs3]) . (^(ssw +
                 (stor[SEMSC3]).sw.(stor[SEMSC3]) +
                 (stor[(SC3&NONPRIV)+SEMSC3]).po.(stor[REL&SEMSC3]) +
                 (stor[ACQ&SEMSC3]).po.(stor[(SC3&NONPRIV)+SEMSC3]))))

  ithbsemsc01 = ^(ssw +
                  (stor[SEMSC01]).sw.(stor[SEMSC01]) +
                  (stor[((SC0+SC1)&NONPRIV)+SEMSC01]).po.(stor[REL&SEMSC01]) +
                  (stor[ACQ&SEMSC01]).po.(stor[((SC0+SC1)&NONPRIV)+SEMSC01]))

  ithbsemsc02 = ^(ssw +
                  (stor[SEMSC02]).sw.(stor[SEMSC02]) +
                  (stor[((SC0+SC2)&NONPRIV)+SEMSC02]).po.(stor[REL&SEMSC02]) +
                  (stor[ACQ&SEMSC02]).po.(stor[((SC0+SC2)&NONPRIV)+SEMSC02]))

  ithbsemsc03 = ^(ssw +
                  (stor[SEMSC03]).sw.(stor[SEMSC03]) +
                  (stor[((SC0+SC3)&NONPRIV)+SEMSC03]).po.(stor[REL&SEMSC03]) +
                  (stor[ACQ&SEMSC03]).po.(stor[((SC0+SC3)&NONPRIV)+SEMSC03]))

  ithbsemsc12 = ^(ssw +
                  (stor[SEMSC12]).sw.(stor[SEMSC12]) +
                  (stor[((SC1+SC2)&NONPRIV)+SEMSC12]).po.(stor[REL&SEMSC12]) +
                  (stor[ACQ&SEMSC12]).po.(stor[((SC1+SC2)&NONPRIV)+SEMSC12]))

  ithbsemsc13 = ^(ssw +
                  (stor[SEMSC13]).sw.(stor[SEMSC13]) +
                  (stor[((SC1+SC3)&NONPRIV)+SEMSC13]).po.(stor[REL&SEMSC13]) +
                  (stor[ACQ&SEMSC13]).po.(stor[((SC1+SC3)&NONPRIV)+SEMSC13]))

  ithbsemsc23 = ^(ssw +
                  (stor[SEMSC23]).sw.(stor[SEMSC23]) +
                  (stor[((SC2+SC3)&NONPRIV)+SEMSC23]).po.(stor[REL&SEMSC23]) +
                  (stor[ACQ&SEMSC23]).po.(stor[((SC2+SC3)&NONPRIV)+SEMSC23]))

  ithbsemsc012 = ^(ssw +
                  (stor[SEMSC012]).sw.(stor[SEMSC012]) +
                  (stor[((SC0+SC1+SC2)&NONPRIV)+SEMSC012]).po.(stor[REL&SEMSC012]) +
                  (stor[ACQ&SEMSC012]).po.(stor[((SC0+SC1+SC2)&NONPRIV)+SEMSC012]))

  ithbsemsc013 = ^(ssw +
                  (stor[SEMSC013]).sw.(stor[SEMSC013]) +
                  (stor[((SC0+SC1+SC3)&NONPRIV)+SEMSC013]).po.(stor[REL&SEMSC013]) +
                  (stor[ACQ&SEMSC013]).po.(stor[((SC0+SC1+SC3)&NONPRIV)+SEMSC013]))

  ithbsemsc023 = ^(ssw +
                  (stor[SEMSC023]).sw.(stor[SEMSC023]) +
                  (stor[((SC0+SC2+SC3)&NONPRIV)+SEMSC023]).po.(stor[REL&SEMSC023]) +
                  (stor[ACQ&SEMSC023]).po.(stor[((SC0+SC2+SC3)&NONPRIV)+SEMSC023]))

  ithbsemsc123 = ^(ssw +
                  (stor[SEMSC123]).sw.(stor[SEMSC123]) +
                  (stor[((SC1+SC2+SC3)&NONPRIV)+SEMSC123]).po.(stor[REL&SEMSC123]) +
                  (stor[ACQ&SEMSC123]).po.(stor[((SC1+SC2+SC3)&NONPRIV)+SEMSC123]))

  ithbsemsc0123 = ^(ssw +
                  (stor[SEMSC0123]).sw.(stor[SEMSC0123]) +
                  (stor[((SC0+SC1+SC2+SC3)&NONPRIV)+SEMSC0123]).po.(stor[REL&SEMSC0123]) +
                  (stor[ACQ&SEMSC0123]).po.(stor[((SC0+SC1+SC2+SC3)&NONPRIV)+SEMSC0123]))

  // happens-before = ithb<SC> or program order
  hb = ithbsemsc0 + ithbsemsc1 + ithbsemsc2 + ithbsemsc3 +
       ithbsemsc01 + ithbsemsc02 + ithbsemsc03 +
       ithbsemsc12 + ithbsemsc13 + ithbsemsc23 +
       ithbsemsc012 + ithbsemsc013 + ithbsemsc023 + ithbsemsc123 +
       ithbsemsc0123 + po

  // Chains of instructions that produce the desired availability/visibility.
  // Example: An AVWG that happens before an AVSH in the same workgroup is
  // enough to make the original write available to the shader domain.
  // "chains & ..." effectively "turns off" nontrivial chains when the feature
  // is not supported by ANDing with the identity relation.
  avsg0 = (stor[SC0 & W & NONPRIV]) . (rc[(po . (stor[SEMAV & SEMSC0])) + (sref & (po . (stor[W])))]) . (stor[SCOPESG+SCOPEWG+SCOPEQF+SCOPEDEV])
  avwg0 = (rc[sref & (avsg0 . (ithbsemsc0 & ssg))]) . avsg0 . (rc[(chains & ithbsemsc0 & ssg) . (stor[SEMAV & SEMSC0])]) . (stor[SCOPEWG+SCOPEQF+SCOPEDEV])
  avqf0 = (rc[sref & (avwg0 . (ithbsemsc0 & swg))]) . avwg0 . (rc[(chains & ithbsemsc0 & swg) . (stor[SEMAV & SEMSC0])]) . (stor[SCOPEQF+SCOPEDEV])
  avdv0 = (rc[sref & (avqf0 . (ithbsemsc0 & sqf))]) . avqf0 . (rc[(chains & ithbsemsc0 & sqf) . (stor[SEMAV & SEMSC0])]) . (stor[SCOPEDEV])

  avsg1 = (stor[SC1 & W & NONPRIV]) . (rc[(po . (stor[SEMAV & SEMSC1])) + (sref & (po . (stor[W])))]) . (stor[SCOPESG+SCOPEWG+SCOPEQF+SCOPEDEV])
  avwg1 = (rc[sref & (avsg1 . (ithbsemsc1 & ssg))]) . avsg1 . (rc[(chains & ithbsemsc1 & ssg) . (stor[SEMAV & SEMSC1])]) . (stor[SCOPEWG+SCOPEQF+SCOPEDEV])
  avqf1 = (rc[sref & (avwg1 . (ithbsemsc1 & swg))]) . avwg1 . (rc[(chains & ithbsemsc1 & swg) . (stor[SEMAV & SEMSC1])]) . (stor[SCOPEQF+SCOPEDEV])
  avdv1 = (rc[sref & (avqf1 . (ithbsemsc1 & sqf))]) . avqf1 . (rc[(chains & ithbsemsc1 & sqf) . (stor[SEMAV & SEMSC1])]) . (stor[SCOPEDEV])

  avsg2 = (stor[SC2 & W & NONPRIV]) . (rc[(po . (stor[SEMAV & SEMSC2])) + (sref & (po . (stor[W])))]) . (stor[SCOPESG+SCOPEWG+SCOPEQF+SCOPEDEV])
  avwg2 = (rc[sref & (avsg2 . (ithbsemsc2 & ssg))]) . avsg2 . (rc[(chains & ithbsemsc2 & ssg) . (stor[SEMAV & SEMSC2])]) . (stor[SCOPEWG+SCOPEQF+SCOPEDEV])
  avqf2 = (rc[sref & (avwg2 . (ithbsemsc2 & swg))]) . avwg2 . (rc[(chains & ithbsemsc2 & swg) . (stor[SEMAV & SEMSC2])]) . (stor[SCOPEQF+SCOPEDEV])
  avdv2 = (rc[sref & (avqf2 . (ithbsemsc2 & sqf))]) . avqf2 . (rc[(chains & ithbsemsc2 & sqf) . (stor[SEMAV & SEMSC2])]) . (stor[SCOPEDEV])

  avsg3 = (stor[SC3 & W & NONPRIV]) . (rc[(po . (stor[SEMAV & SEMSC3])) + (sref & (po . (stor[W])))]) . (stor[SCOPESG+SCOPEWG+SCOPEQF+SCOPEDEV])
  avwg3 = (rc[sref & (avsg3 . (ithbsemsc3 & ssg))]) . avsg3 . (rc[(chains & ithbsemsc3 & ssg) . (stor[SEMAV & SEMSC3])]) . (stor[SCOPEWG+SCOPEQF+SCOPEDEV])
  avqf3 = (rc[sref & (avwg3 . (ithbsemsc3 & swg))]) . avwg3 . (rc[(chains & ithbsemsc3 & swg) . (stor[SEMAV & SEMSC3])]) . (stor[SCOPEQF+SCOPEDEV])
  avdv3 = (rc[sref & (avqf3 . (ithbsemsc3 & sqf))]) . avqf3 . (rc[(chains & ithbsemsc3 & sqf) . (stor[SEMAV & SEMSC3])]) . (stor[SCOPEDEV])

  vissg0 = (stor[SCOPESG+SCOPEWG+SCOPEQF+SCOPEDEV]) . (rc[((stor[SEMVIS & SEMSC0]) . po) + (sref & ((stor[R]) . po))]) . (stor[SC0 & R & NONPRIV])
  viswg0 = (stor[SCOPEWG+SCOPEQF+SCOPEDEV]) . (rc[(stor[SEMVIS & SEMSC0]) . (chains & ithbsemsc0 & ssg)]) . vissg0 . (rc[sref & ((ssg & ithbsemsc0) . vissg0)])
  visqf0 = (stor[SCOPEQF+SCOPEDEV]) . (rc[(stor[SEMVIS & SEMSC0]) . (chains & ithbsemsc0 & swg)]) . viswg0 . (rc[sref & ((swg & ithbsemsc0) . viswg0)])
  visdv0 = (stor[SCOPEDEV]) . (rc[(stor[SEMVIS & SEMSC0]) . (chains & ithbsemsc0 & sqf)]) . visqf0 . (rc[sref & ((sqf & ithbsemsc0) . visqf0)])

  vissg1 = (stor[SCOPESG+SCOPEWG+SCOPEQF+SCOPEDEV]) . (rc[((stor[SEMVIS & SEMSC1]) . po) + (sref & ((stor[R]) . po))]) . (stor[SC1 & R & NONPRIV])
  viswg1 = (stor[SCOPEWG+SCOPEQF+SCOPEDEV]) . (rc[(stor[SEMVIS & SEMSC1]) . (chains & ithbsemsc1 & ssg)]) . vissg1 . (rc[sref & ((ssg & ithbsemsc1) . vissg1)])
  visqf1 = (stor[SCOPEQF+SCOPEDEV]) . (rc[(stor[SEMVIS & SEMSC1]) . (chains & ithbsemsc1 & swg)]) . viswg1 . (rc[sref & ((swg & ithbsemsc1) . viswg1)])
  visdv1 = (stor[SCOPEDEV]) . (rc[(stor[SEMVIS & SEMSC1]) . (chains & ithbsemsc1 & sqf)]) . visqf1 . (rc[sref & ((sqf & ithbsemsc1) . visqf1)])

  vissg2 = (stor[SCOPESG+SCOPEWG+SCOPEQF+SCOPEDEV]) . (rc[((stor[SEMVIS & SEMSC2]) . po) + (sref & ((stor[R]) . po))]) . (stor[SC2 & R & NONPRIV])
  viswg2 = (stor[SCOPEWG+SCOPEQF+SCOPEDEV]) . (rc[(stor[SEMVIS & SEMSC2]) . (chains & ithbsemsc2 & ssg)]) . vissg2 . (rc[sref & ((ssg & ithbsemsc2) . vissg2)])
  visqf2 = (stor[SCOPEQF+SCOPEDEV]) . (rc[(stor[SEMVIS & SEMSC2]) . (chains & ithbsemsc2 & swg)]) . viswg2 . (rc[sref & ((swg & ithbsemsc2) . viswg2)])
  visdv2 = (stor[SCOPEDEV]) . (rc[(stor[SEMVIS & SEMSC2]) . (chains & ithbsemsc2 & sqf)]) . visqf2 . (rc[sref & ((sqf & ithbsemsc2) . visqf2)])

  vissg3 = (stor[SCOPESG+SCOPEWG+SCOPEQF+SCOPEDEV]) . (rc[((stor[SEMVIS & SEMSC3]) . po) + (sref & ((stor[R]) . po))]) . (stor[SC3 & R & NONPRIV])
  viswg3 = (stor[SCOPEWG+SCOPEQF+SCOPEDEV]) . (rc[(stor[SEMVIS & SEMSC3]) . (chains & ithbsemsc3 & ssg)]) . vissg3 . (rc[sref & ((ssg & ithbsemsc3) . vissg3)])
  visqf3 = (stor[SCOPEQF+SCOPEDEV]) . (rc[(stor[SEMVIS & SEMSC3]) . (chains & ithbsemsc3 & swg)]) . viswg3 . (rc[sref & ((swg & ithbsemsc3) . viswg3)])
  visdv3 = (stor[SCOPEDEV]) . (rc[(stor[SEMVIS & SEMSC3]) . (chains & ithbsemsc3 & sqf)]) . visqf3 . (rc[sref & ((sqf & ithbsemsc3) . visqf3)])

  schb = ((stor[SC0]) . ithbsemsc0) + ((stor[SC1]) . ithbsemsc1) + ((stor[SC2]) . ithbsemsc2) + ((stor[SC3]) . ithbsemsc3)
  hbsc = (ithbsemsc0 . (stor[SC0])) + (ithbsemsc1 . (stor[SC1])) + (ithbsemsc2 . (stor[SC2])) + (ithbsemsc3 . (stor[SC3]))
  schbsc = (ithbsemsc0 & (SC0 -> SC0)) + (ithbsemsc1 & (SC1 -> SC1)) + (ithbsemsc2 & (SC2 -> SC2)) + (ithbsemsc3 & (SC3 -> SC3))
  schbsca = (ithbsemsc01 & ((SC0 -> SC1) + (SC1 -> SC0))) +
              (ithbsemsc02 & ((SC0 -> SC2) + (SC2 -> SC0))) +
              (ithbsemsc03 & ((SC0 -> SC3) + (SC3 -> SC0))) +
              (ithbsemsc12 & ((SC1 -> SC2) + (SC2 -> SC1))) +
              (ithbsemsc13 & ((SC1 -> SC3) + (SC3 -> SC1))) +
              (ithbsemsc23 & ((SC2 -> SC3) + (SC3 -> SC2)))

  locord = sloc & (
    ((stor[R]) . ^ssw . (stor[R+W])) +
    ((stor[W]) . schb . (stor[AVDEVICE]) . hbsc . (stor[W])) +
    ((stor[W]) . schb . (stor[AVDEVICE]) . hb . (stor[VISDEVICE]) . hbsc . (stor[R])) +
    ((stor[R&NONPRIV]) . (schbsc + schbsca) . (stor[(R+W)&NONPRIV])) +
    (sref & (
      ((po + schbsc) & sthd) +
      ((stor[SC0&W&NONPRIV]) . avsg0 . (ithbsemsc0 & ssg) . (stor[SC0&W&NONPRIV])) +
      ((stor[SC0&W&NONPRIV]) . avwg0 . (ithbsemsc0 & swg) . (stor[SC0&W&NONPRIV])) +
      ((stor[SC0&W&NONPRIV]) . avqf0 . (ithbsemsc0 & sqf) . (stor[SC0&W&NONPRIV])) +
      ((stor[SC0&W&NONPRIV]) . avdv0 . ithbsemsc0 . (stor[SC0&W&NONPRIV])) +
      ((stor[SC1&W&NONPRIV]) . avsg1 . (ithbsemsc1 & ssg) . (stor[SC1&W&NONPRIV])) +
      ((stor[SC1&W&NONPRIV]) . avwg1 . (ithbsemsc1 & swg) . (stor[SC1&W&NONPRIV])) +
      ((stor[SC1&W&NONPRIV]) . avqf1 . (ithbsemsc1 & sqf) . (stor[SC1&W&NONPRIV])) +
      ((stor[SC1&W&NONPRIV]) . avdv1 . ithbsemsc1 . (stor[SC1&W&NONPRIV])) +
      ((stor[SC2&W&NONPRIV]) . avsg2 . (ithbsemsc2 & ssg) . (stor[SC2&W&NONPRIV])) +
      ((stor[SC2&W&NONPRIV]) . avwg2 . (ithbsemsc2 & swg) . (stor[SC2&W&NONPRIV])) +
      ((stor[SC2&W&NONPRIV]) . avqf2 . (ithbsemsc2 & sqf) . (stor[SC2&W&NONPRIV])) +
      ((stor[SC2&W&NONPRIV]) . avdv2 . ithbsemsc2 . (stor[SC2&W&NONPRIV])) +
      ((stor[SC3&W&NONPRIV]) . avsg3 . (ithbsemsc3 & ssg) . (stor[SC3&W&NONPRIV])) +
      ((stor[SC3&W&NONPRIV]) . avwg3 . (ithbsemsc3 & swg) . (stor[SC3&W&NONPRIV])) +
      ((stor[SC3&W&NONPRIV]) . avqf3 . (ithbsemsc3 & sqf) . (stor[SC3&W&NONPRIV])) +
      ((stor[SC3&W&NONPRIV]) . avdv3 . ithbsemsc3 . (stor[SC3&W&NONPRIV])) +
      ((stor[SC0&W&NONPRIV]) . avsg0 . (ithbsemsc0 & ssg) . vissg0 . (stor[SC0&R&NONPRIV])) +
      ((stor[SC0&W&NONPRIV]) . avwg0 . (ithbsemsc0 & swg) . viswg0 . (stor[SC0&R&NONPRIV])) +
      ((stor[SC0&W&NONPRIV]) . avqf0 . (ithbsemsc0 & sqf) . visqf0 . (stor[SC0&R&NONPRIV])) +
      ((stor[SC0&W&NONPRIV]) . avdv0 . ithbsemsc0 . visdv0 . (stor[SC0&R&NONPRIV])) +
      ((stor[SC1&W&NONPRIV]) . avsg1 . (ithbsemsc1 & ssg) . vissg1 . (stor[SC1&R&NONPRIV])) +
      ((stor[SC1&W&NONPRIV]) . avwg1 . (ithbsemsc1 & swg) . viswg1 . (stor[SC1&R&NONPRIV])) +
      ((stor[SC1&W&NONPRIV]) . avqf1 . (ithbsemsc1 & sqf) . visqf1 . (stor[SC1&R&NONPRIV])) +
      ((stor[SC1&W&NONPRIV]) . avdv1 . ithbsemsc1 . visdv1 . (stor[SC1&R&NONPRIV])) +
      ((stor[SC2&W&NONPRIV]) . avsg2 . (ithbsemsc2 & ssg) . vissg2 . (stor[SC2&R&NONPRIV])) +
      ((stor[SC2&W&NONPRIV]) . avwg2 . (ithbsemsc2 & swg) . viswg2 . (stor[SC2&R&NONPRIV])) +
      ((stor[SC2&W&NONPRIV]) . avqf2 . (ithbsemsc2 & sqf) . visqf2 . (stor[SC2&R&NONPRIV])) +
      ((stor[SC2&W&NONPRIV]) . avdv2 . ithbsemsc2 . visdv2 . (stor[SC2&R&NONPRIV])) +
      ((stor[SC3&W&NONPRIV]) . avsg3 . (ithbsemsc3 & ssg) . vissg3 . (stor[SC3&R&NONPRIV])) +
      ((stor[SC3&W&NONPRIV]) . avwg3 . (ithbsemsc3 & swg) . viswg3 . (stor[SC3&R&NONPRIV])) +
      ((stor[SC3&W&NONPRIV]) . avqf3 . (ithbsemsc3 & sqf) . visqf3 . (stor[SC3&R&NONPRIV])) +
      ((stor[SC3&W&NONPRIV]) . avdv3 . ithbsemsc3 . visdv3 . (stor[SC3&R&NONPRIV]))
  )))

  // From-read (aka reads-before) are (read,write) pairs where the read reads a
  // value before the write in atomic modification order or ordered writes to the same location
  // (i.e. the inverse of reads-from joined with asmo or locord).
  // For reads that read-from init, they from-read all writes at the same location.
  fr = (~rf . co) + ((stor[RFINIT]) . sloc . (stor[W])) - iden
  sfr = (~rf . asmo) + ((stor[RFINIT]) . sloc . (stor[W])) - iden

  // data race = same location, at least one is a write, not equal,
  // not mutually ordered atomics, not location ordered either direction
  dr = sloc & ((W -> W) + (W -> R) + (R -> W) - mutordatom - iden - rai[locord])

  // visible to = location ordered W->R with no intervening write (W->W->R)
  visto = imm[(stor[W]) . locord] . (stor[R])
}

pred consistent[X:Exec] {
  // consistency: locord, rf, sfr, asmo must not form cycles
  is_acyclic[X.locord + X.rf + X.sfr + X.asmo]

  // consistency: load cannot read-from a value that is shadowed by another write
  no X.rf & twoplus[stor[X.W] . (X.locord)]

  // consistency: coherence order
  no (((X.W) -> (X.W)) & (X.locord)) - (X.co)

  // consistency: atomic
  no (iden & ((X.fr) . (X.co)))
}

pred racefree[X:Exec] {
  no X.dr
}

pred locordcomplete[X:Exec] {
  // In a race-free program, any reads and writes at the same location must
  // be ordered by locord and/or mutordatom
  rai[X.locord]+X.mutordatom-((X.R-X.W)->(X.R-X.W)) = X.sloc-iden-((X.R-X.W)->(X.R-X.W))
}

// Asserts that should be true for all executions:

// locord only relates operations at the same location
assert AssertLocordSameLoc { all X : Exec | X.locord in X.sloc }

// locord is acyclic
assert AssertLocordAcyclic { all X : Exec | !consistent[X] || is_acyclic[X.locord] }

// if (consistent && racefree) locordcomplete
assert AssertLocordComplete1 { all X : Exec | !(racefree[X] && consistent[X]) || locordcomplete[X] }

// if (locordcomplete && consistent) racefree
assert AssertLocordComplete2 { all X : Exec | !(locordcomplete[X] && consistent[X]) || racefree[X] }

// can't synchronize-with yourself
// (too slow to run, in practice)
assert AssertNoSwSelf { all X : Exec | !consistent[X] || no ((X.sw) & iden) }

// no (W->W->R) in visto
assert AssertVisTo { all X : Exec | no ((X.visto) & ((stor[X.W]) . (X.locord) . (stor[X.W]) . (X.locord) . (stor[X.R]))) }
