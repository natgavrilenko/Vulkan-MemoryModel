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
  EV : set E,
  W, R, F : set E,
  A, ACQ, REL: set E,
  SC0, SC1, SC2, SC3 : set E,
  SC01, SC02, SC03, SC12, SC13, SC23 : set E,
  SC012, SC013, SC023, SC123, SC0123 : set E,
  SEMSC0, SEMSC1, SEMSC2, SEMSC3 : set E,
  SEMSC01, SEMSC02, SEMSC03, SEMSC12, SEMSC13, SEMSC23 : set E,
  SEMSC012, SEMSC013, SEMSC023, SEMSC123, SEMSC0123 : set E,
  SCOPESG, SCOPEWG, SCOPEQF, SCOPEDEV : set E,
  SG, WG, QF, DV : set E,
  CBAR : set E, // control barrier
  RFINIT : set E, // reads that read-from the initial value
  SEMAV, SEMVIS : set E, // memory semantics for availability/visibility operations
  AVDEVICE, VISDEVICE : set E, // availability/visibility op to device domain
  NONPRIV : set E,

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
  sc2sem : E->E,
  sem2sc : E->E,
  inscope : E->E, // are a,b in each other's memory scope instance
  mutordatom : E->E, // mututally ordered atomics (same loc, inscope)
  sloc : E->E, // same location (roughly, transitive closure of pgmsloc)
  sref : E->E, // same reference (roughly, transitive closure of pgmsref + stor[R+W])
  avvisinc, apo : E->E,

  // dynamic relations established at runtime
  rf, fr, asmo : E->E,
  rs, hypors, swra, swbar, sw: E->E,
  ithb0, ithb1, ithb2, ithb3 : E->E,
  ithb01, ithb02, ithb03, ithb12, ithb13, ithb23 : E->E,
  ithb012, ithb013, ithb023, ithb123, ithb0123 : E->E,
  hb, ahb: E->E,
  avsg, avwg, avqf, avdv, vissg, viswg, visqf, visdv: E->E,
  locord: E->E,
  dr: E->E,
  visto: E->E,

  AV, VIS : set E, // TODO: Reduced to scope in the simplified model, kept for the original model only
} {
  po = ^immpo
  sloc = ^(rai[pgmsloc]) + stor[R+W]
  sref = sloc & (^(rai[pgmsref]) + stor[R+W])

  DV = SCOPEDEV
  QF = DV + SCOPEQF
  WG = QF + SCOPEWG
  SG = WG + SCOPESG

  SC01 = SC0+SC1
  SC02 = SC0+SC2
  SC03 = SC0+SC3
  SC12 = SC1+SC2
  SC13 = SC1+SC3
  SC23 = SC2+SC3
  SC012 = SC01+SC2
  SC013 = SC01+SC3
  SC023 = SC02+SC3
  SC123 = SC12+SC3
  SC0123 = SC012+SC3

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

  sc2sem = (SC0 -> SEMSC0) + (SC1 -> SEMSC1) + (SC2 -> SEMSC2) + (SC3 -> SEMSC3)
  sem2sc = (SEMSC0 -> SC0) + (SEMSC1 -> SC1) + (SEMSC2 -> SC2) + (SEMSC3 -> SC3)

  inscope = (DV -> DV) + (sqf & (QF -> QF)) + (swg & (WG -> WG)) + (ssg & (SG -> SG))
  mutordatom = (sref & (A -> A) & inscope) - iden
  rai[asmo] = (W -> W) & mutordatom

  rs = (stor[REL]) . (rc[(stor[F]) . (po & sem2sc)]) . (stor[W&A]) . *((imm[asmo]) . (stor[R&W]))
  swra = rs . (rf & mutordatom) . (rc[(po & sc2sem) . (stor[F])]) . (stor[ACQ])
  swbar = (stor[REL & F]) . (rc[po]) . ((scbarinst & inscope) - iden) . (rc[po]) . (stor[ACQ & F])
  sw = inscope & (swra + swbar)

  ithb0 = ^(ssw +
    (stor[SEMSC0]).sw.(stor[SEMSC0]) +
    (stor[SC0+SEMSC0]).po.(stor[REL&SEMSC0]) +
    (stor[ACQ&SEMSC0]).po.(stor[SC0+SEMSC0]))

  ithb1 = ^(ssw +
    (stor[SEMSC1]).sw.(stor[SEMSC1]) +
    (stor[SC1+SEMSC1]).po.(stor[REL&SEMSC1]) +
    (stor[ACQ&SEMSC1]).po.(stor[SC1+SEMSC1]))

  ithb2 = ^(ssw +
    (stor[SEMSC2]).sw.(stor[SEMSC2]) +
    (stor[SC2+SEMSC2]).po.(stor[REL&SEMSC2]) +
    (stor[ACQ&SEMSC2]).po.(stor[SC2+SEMSC2]))

  ithb3 = ^(ssw +
    (stor[SEMSC3]).sw.(stor[SEMSC3]) +
    (stor[SC3+SEMSC3]).po.(stor[REL&SEMSC3]) +
    (stor[ACQ&SEMSC3]).po.(stor[SC3+SEMSC3]))

  ithb01 = ^(ssw +
     (stor[SEMSC01]).sw.(stor[SEMSC01]) +
     (stor[SC01+SEMSC01]).po.(stor[REL&SEMSC01]) +
     (stor[ACQ&SEMSC01]).po.(stor[SC01+SEMSC01]))

  ithb02 = ^(ssw +
     (stor[SEMSC02]).sw.(stor[SEMSC02]) +
     (stor[SC02+SEMSC02]).po.(stor[REL&SEMSC02]) +
     (stor[ACQ&SEMSC02]).po.(stor[SC02+SEMSC02]))

  ithb03 = ^(ssw +
     (stor[SEMSC03]).sw.(stor[SEMSC03]) +
     (stor[SC03+SEMSC03]).po.(stor[REL&SEMSC03]) +
     (stor[ACQ&SEMSC03]).po.(stor[SC03+SEMSC03]))

  ithb12 = ^(ssw +
     (stor[SEMSC12]).sw.(stor[SEMSC12]) +
     (stor[SC12+SEMSC12]).po.(stor[REL&SEMSC12]) +
     (stor[ACQ&SEMSC12]).po.(stor[SC12+SEMSC12]))

  ithb13 = ^(ssw +
     (stor[SEMSC13]).sw.(stor[SEMSC13]) +
     (stor[SC13+SEMSC13]).po.(stor[REL&SEMSC13]) +
     (stor[ACQ&SEMSC13]).po.(stor[SC13+SEMSC13]))

  ithb23 = ^(ssw +
     (stor[SEMSC23]).sw.(stor[SEMSC23]) +
     (stor[SC23+SEMSC23]).po.(stor[REL&SEMSC23]) +
     (stor[ACQ&SEMSC23]).po.(stor[SC23+SEMSC23]))

  ithb012 = ^(ssw +
     (stor[SEMSC012]).sw.(stor[SEMSC012]) +
     (stor[SC012+SEMSC012]).po.(stor[REL&SEMSC012]) +
     (stor[ACQ&SEMSC012]).po.(stor[SC012+SEMSC012]))

  ithb013 = ^(ssw +
     (stor[SEMSC013]).sw.(stor[SEMSC013]) +
     (stor[SC013+SEMSC013]).po.(stor[REL&SEMSC013]) +
     (stor[ACQ&SEMSC013]).po.(stor[SC013+SEMSC013]))

  ithb023 = ^(ssw +
     (stor[SEMSC023]).sw.(stor[SEMSC023]) +
     (stor[SC023+SEMSC023]).po.(stor[REL&SEMSC023]) +
     (stor[ACQ&SEMSC023]).po.(stor[SC023+SEMSC023]))

  ithb123 = ^(ssw +
     (stor[SEMSC123]).sw.(stor[SEMSC123]) +
     (stor[SC123+SEMSC123]).po.(stor[REL&SEMSC123]) +
     (stor[ACQ&SEMSC123]).po.(stor[SC123+SEMSC123]))

  ithb0123 = ^(ssw +
     (stor[SEMSC0123]).sw.(stor[SEMSC0123]) +
     (stor[SC0123+SEMSC0123]).po.(stor[REL&SEMSC0123]) +
     (stor[ACQ&SEMSC0123]).po.(stor[SC0123+SEMSC0123]))

  hb = po +
    ithb0 + ithb1 + ithb2 + ithb3 +
    ithb01 + ithb02 + ithb03 + ithb12 + ithb13 + ithb23 +
    ithb012 + ithb013 + ithb023 + ithb123 + ithb0123

  avvisinc = ((stor[SG]) . sref) + (sref . (stor[SG])) + (sc2sem . (stor[SEMAV])) + ((stor[SEMVIS]) . sem2sc)
  apo = rc[po] & avvisinc
  ahb = hb & avvisinc

  avsg = stor[SG & (W + SEMAV)]
  avwg = (chains & (rc[avsg . (ssg & ahb)])) . (stor[WG & (W + SEMAV)])
  avqf = (chains & (rc[avsg . (ssg & ahb)]) . (rc[avwg . (swg & ahb)])) . (stor[QF & (W + SEMAV)])
  avdv = (chains & (rc[avsg . (ssg & ahb)]) . (rc[avwg . (swg & ahb)]) . (rc[avqf . (sqf & ahb)])) . (stor[DV & (W + SEMAV)])

  vissg = stor[SG & (R + SEMVIS)]
  viswg = (stor[WG & (R + SEMVIS)]) . (chains & (rc[(ssg & ahb) . vissg]))
  visqf = (stor[QF & (R + SEMVIS)]) . (chains & (rc[(swg & ahb) . viswg]) . (rc[(ssg & ahb) . vissg]))
  visdv = (stor[DV & (R + SEMVIS)]) . (chains & (rc[(sqf & ahb) . visqf]) . (rc[(swg & ahb) . viswg]) . (rc[(ssg & ahb) . vissg]))

  locord = sloc & (
    ((stor[R]) . ^ssw . (stor[R+W])) +
    ((stor[W]) . hb . (stor[AVDEVICE]) . hb . (stor[W])) +
    ((stor[W]) . hb . (stor[AVDEVICE]) . hb . (stor[VISDEVICE]) . hb . (stor[R])) +
    ((stor[R & NONPRIV]) . hb . (stor[(R+W) & NONPRIV])) +
    sref & ((hb & sthd) +
        ((stor[W & NONPRIV]) . apo . avsg . (hb & ssg) . (stor[W & NONPRIV])) +
        ((stor[W & NONPRIV]) . apo . avwg . (hb & swg) . (stor[W & NONPRIV])) +
        ((stor[W & NONPRIV]) . apo . avqf . (hb & sqf) . (stor[W & NONPRIV])) +
        ((stor[W & NONPRIV]) . apo . avdv . hb . (stor[W & NONPRIV])) +
        ((stor[W & NONPRIV]) . apo . avsg . (hb & ssg) . vissg . apo . (stor[R & NONPRIV])) +
        ((stor[W & NONPRIV]) . apo . avwg . (hb & swg) . viswg . apo . (stor[R & NONPRIV])) +
        ((stor[W & NONPRIV]) . apo . avqf . (hb & sqf) . visqf . apo . (stor[R & NONPRIV])) +
        ((stor[W & NONPRIV]) . apo . avdv . hb . visdv . apo . (stor[R & NONPRIV]))))

  fr = (~rf . (asmo + ((W -> W) & locord))) + (sloc & (RFINIT -> W)) - iden
  dr = sloc - ((R - W) -> (R - W)) - iden - mutordatom - rai[locord]

  // visible to = location ordered W->R with no intervening write (W->W->R)
  visto = imm[(stor[W]) . locord] . (stor[R])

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

  // All atomics and fences have a single scope
  A+F+CBAR in SCOPESG+SCOPEWG+SCOPEQF+SCOPEDEV
  no SCOPEQF&SCOPEDEV
  no SCOPEWG&SCOPEDEV
  no SCOPESG&SCOPEDEV
  no SCOPEWG&SCOPEQF
  no SCOPESG&SCOPEQF
  no SCOPESG&SCOPEWG

  // There is a unique storage class for each memory access.
  SC0+SC1+SC2+SC3 = R+W
  no (SC0&(SC1+SC2+SC3))+(SC1&(SC2+SC3))+(SC2&SC3)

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

  // nonpriv is only meaningful for memory accesses
  NONPRIV in R+W

  // Atomic operations are always considered non-private
  A in NONPRIV

  // availability/visibility semantics in REL/ACQ only, respectively
  SEMAV in REL
  SEMVIS in ACQ

  // AV/VISDEVICE are not reads/writes, don't have storage classes, etc. They are
  // special operation invoked outside of a shader.
  no (R+W+F+CBAR+RFINIT+ACQ+REL+SC0+SC1+SC2+SC3+SEMSC0+SEMSC1+SEMSC2+SEMSC3)&(AVDEVICE+VISDEVICE)
  no AVDEVICE&VISDEVICE

  // All acquire/release ops have one or more semantics storage classes
  ACQ+REL = SEMSC0+SEMSC1+SEMSC2+SEMSC3

  strict_partial_order[asmo]

  // reads, writes, fences, barriers, and av/vis ops are the entire set of events
  R+W+F+CBAR+AVDEVICE+VISDEVICE = EV

  // memory accesses are disjoint from barriers
  // NOTE: Some CBARs are fences
  no ((R+W)&(F+CBAR))

  // program order is a subset of same-thread
  po in sthd

  strict_partial_order[po]
  // po relates everything in a thread
  (sthd - iden) = rai[po]

  // sthd is an equivalence relation
  is_equivalence[sthd, EV]
  // sloc is an equivalence relation over R+W
  is_equivalence[sloc, R+W]
}

pred consistent[X:Exec] {
  // consistency: locord, rf, fr, asmo must not form cycles
  is_acyclic[X.locord + X.rf + X.fr + X.asmo]

  // consistency: non-atomic cannot read-from a value that is shadowed by another write
  no (X.rf . (stor[X.R - X.A])) & twoplus[stor[X.W] . (X.locord)]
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
