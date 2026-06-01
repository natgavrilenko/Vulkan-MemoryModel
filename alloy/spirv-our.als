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
  SEMSC0, SEMSC1, SEMSC2, SEMSC3 : set E,
  SEMSC01, SEMSC02, SEMSC03, SEMSC12, SEMSC13, SEMSC23 : set E,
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

  // dynamic relations established at runtime
  co, rf, fr, asmo, asrf : E->E,
  rs, hypors, swra, swbar, sw: E->E,
  ithb0, ithb1, ithb2, ithb3 : E->E,
  ithb01, ithb02, ithb03, ithb12, ithb13, ithb23 : E->E,
  hhb: E->E,
  schb, hbsc, schbsc, schbsca : E->E,

  avinc0, avinc1, avinc2, avinc3, visinc0, visinc1, visinc2, visinc3 : E->E,
  avsg0, avsg1, avsg2, avsg3 : E->E,
  avwg0, avwg1, avwg2, avwg3 : E->E,
  avqf0, avqf1, avqf2, avqf3 : E->E,
  avdv0, avdv1, avdv2, avdv3 : E->E,
  vissg0, vissg1, vissg2, vissg3 : E->E,
  viswg0, viswg1, viswg2, viswg3 : E->E,
  visqf0, visqf1, visqf2, visqf3 : E->E,
  visdv0, visdv1, visdv2, visdv3 : E->E,
  vissg, viswg, visqf, visdv: E->E,
  sgvis, wgvis, qfvis, dvvis: E->E,
  obsghb, obwghb, obqfhb, obdvhb: E->E,
  avsghb, avwghb, avqfhb, avdvhb: E->E,

  myord1, myord2 : E->E,
  locord, locordh, locordp, locordi, locordd: E->E,
  dr: E->E,
  visto: E->E,

  AV, VIS : set E, // TODO: Reduced to scope in the simplified model, kept for the original model only
} {
  po = ^immpo
  sloc = ^(rai[pgmsloc]) + stor[R+W]
  sref = sloc & (^(rai[pgmsref]) + stor[R+W])
  fr = (~rf . co) + (sloc & (RFINIT -> W)) - iden
  hhb = po + ^ssw
  strict_partial_order[co]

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

  SEMSC01 = SEMSC0&SEMSC1
  SEMSC02 = SEMSC0&SEMSC2
  SEMSC03 = SEMSC0&SEMSC3
  SEMSC12 = SEMSC1&SEMSC2
  SEMSC13 = SEMSC1&SEMSC3
  SEMSC23 = SEMSC2&SEMSC3

  sc2sem = (SC0 -> SEMSC0) + (SC1 -> SEMSC1) + (SC2 -> SEMSC2) + (SC3 -> SEMSC3)
  sem2sc = (SEMSC0 -> SC0) + (SEMSC1 -> SC1) + (SEMSC2 -> SC2) + (SEMSC3 -> SC3)

  inscope = (DV -> DV) + (sqf & (QF -> QF)) + (swg & (WG -> WG)) + (ssg & (SG -> SG))
  mutordatom = (sref & (A -> A) & inscope) - iden
  asrf = rf & mutordatom
  asmo = co & mutordatom

  rs = (stor[REL]) . (rc[(stor[F]) . (po & sem2sc)]) . (stor[W&A]) . *((imm[asmo]) . (stor[R&W]))
  swra = rs . asrf . (rc[(po & sc2sem) . (stor[F])]) . (stor[ACQ])
  swbar = (stor[REL & F]) . (rc[po]) . ((scbarinst & inscope) - iden) . (rc[po]) . (stor[ACQ & F])
  sw = inscope & (swra + swbar)

  ithb0 = ^(ssw +
    (stor[SEMSC0]).sw.(stor[SEMSC0]) +
    (stor[(NONPRIV&SC0)+SEMSC0]).po.(stor[REL&SEMSC0]) +
    (stor[ACQ&SEMSC0]).po.(stor[(NONPRIV&SC0)+SEMSC0]))

  ithb1 = ^(ssw +
    (stor[SEMSC1]).sw.(stor[SEMSC1]) +
    (stor[(NONPRIV&SC1)+SEMSC1]).po.(stor[REL&SEMSC1]) +
    (stor[ACQ&SEMSC1]).po.(stor[(NONPRIV&SC1)+SEMSC1]))

  ithb2 = ^(ssw +
    (stor[SEMSC2]).sw.(stor[SEMSC2]) +
    (stor[(NONPRIV&SC2)+SEMSC2]).po.(stor[REL&SEMSC2]) +
    (stor[ACQ&SEMSC2]).po.(stor[(NONPRIV&SC2)+SEMSC2]))

  ithb3 = ^(ssw +
    (stor[SEMSC3]).sw.(stor[SEMSC3]) +
    (stor[(NONPRIV&SC3)+SEMSC3]).po.(stor[REL&SEMSC3]) +
    (stor[ACQ&SEMSC3]).po.(stor[(NONPRIV&SC3)+SEMSC3]))

  ithb01 = ^(ssw +
     (stor[SEMSC01]).sw.(stor[SEMSC01]) +
     (stor[(NONPRIV&SC01)+SEMSC01]).po.(stor[REL&SEMSC01]) +
     (stor[ACQ&SEMSC01]).po.(stor[(NONPRIV&SC01)+SEMSC01]))

  ithb02 = ^(ssw +
     (stor[SEMSC02]).sw.(stor[SEMSC02]) +
     (stor[(NONPRIV&SC02)+SEMSC02]).po.(stor[REL&SEMSC02]) +
     (stor[ACQ&SEMSC02]).po.(stor[(NONPRIV&SC02)+SEMSC02]))

  ithb03 = ^(ssw +
     (stor[SEMSC03]).sw.(stor[SEMSC03]) +
     (stor[(NONPRIV&SC03)+SEMSC03]).po.(stor[REL&SEMSC03]) +
     (stor[ACQ&SEMSC03]).po.(stor[(NONPRIV&SC03)+SEMSC03]))

  ithb12 = ^(ssw +
     (stor[SEMSC12]).sw.(stor[SEMSC12]) +
     (stor[(NONPRIV&SC12)+SEMSC12]).po.(stor[REL&SEMSC12]) +
     (stor[ACQ&SEMSC12]).po.(stor[(NONPRIV&SC12)+SEMSC12]))

  ithb13 = ^(ssw +
     (stor[SEMSC13]).sw.(stor[SEMSC13]) +
     (stor[(NONPRIV&SC13)+SEMSC13]).po.(stor[REL&SEMSC13]) +
     (stor[ACQ&SEMSC13]).po.(stor[(NONPRIV&SC13)+SEMSC13]))

  ithb23 = ^(ssw +
     (stor[SEMSC23]).sw.(stor[SEMSC23]) +
     (stor[(NONPRIV&SC23)+SEMSC23]).po.(stor[REL&SEMSC23]) +
     (stor[ACQ&SEMSC23]).po.(stor[(NONPRIV&SC23)+SEMSC23]))

  schb = ((stor[SC0]) . ithb0) + ((stor[SC1]) . ithb1) + ((stor[SC2]) . ithb2) + ((stor[SC3]) . ithb3)
  hbsc = (ithb0 . (stor[SC0])) + (ithb1 . (stor[SC1])) + (ithb2 . (stor[SC2])) + (ithb3 . (stor[SC3]))
  schbsc = (ithb0 & (SC0->SC0)) + (ithb1 & (SC1->SC1)) + (ithb2 & (SC2->SC2)) + (ithb3 & (SC3->SC3))
  schbsca = (ithb01 & ((SC0->SC1) + (SC1->SC0))) +
            (ithb02 & ((SC0->SC2) + (SC2->SC0))) +
            (ithb03 & ((SC0->SC3) + (SC3->SC0))) +
            (ithb12 & ((SC1->SC2) + (SC2->SC1))) +
            (ithb13 & ((SC1->SC3) + (SC3->SC1))) +
            (ithb23 & ((SC2->SC3) + (SC3->SC2)))

  avinc0 = (chains & ithb0) . (stor[SEMAV & SEMSC0])
  avinc1 = (chains & ithb1) . (stor[SEMAV & SEMSC1])
  avinc2 = (chains & ithb2) . (stor[SEMAV & SEMSC2])
  avinc3 = (chains & ithb3) . (stor[SEMAV & SEMSC3])

  visinc0 = (stor[SEMVIS & SEMSC0]) . (chains & ithb0)
  visinc1 = (stor[SEMVIS & SEMSC1]) . (chains & ithb1)
  visinc2 = (stor[SEMVIS & SEMSC2]) . (chains & ithb2)
  visinc3 = (stor[SEMVIS & SEMSC3]) . (chains & ithb3)

  avsg0 = (stor[W & NONPRIV & SC0]) . (rc[po . (stor[SEMSC0 & SEMAV])]) . (stor[SG])
  avsg1 = (stor[W & NONPRIV & SC1]) . (rc[po . (stor[SEMSC1 & SEMAV])]) . (stor[SG])
  avsg2 = (stor[W & NONPRIV & SC2]) . (rc[po . (stor[SEMSC2 & SEMAV])]) . (stor[SG])
  avsg3 = (stor[W & NONPRIV & SC3]) . (rc[po . (stor[SEMSC3 & SEMAV])]) . (stor[SG])

  avwg0 = avsg0 . (rc[ssg & avinc0]) . (stor[WG])
  avwg1 = avsg1 . (rc[ssg & avinc1]) . (stor[WG])
  avwg2 = avsg2 . (rc[ssg & avinc2]) . (stor[WG])
  avwg3 = avsg3 . (rc[ssg & avinc3]) . (stor[WG])

  avqf0 = avwg0 . (rc[swg & avinc0]) . (stor[QF])
  avqf1 = avwg1 . (rc[swg & avinc1]) . (stor[QF])
  avqf2 = avwg2 . (rc[swg & avinc2]) . (stor[QF])
  avqf3 = avwg3 . (rc[swg & avinc3]) . (stor[QF])

  avdv0 = avqf0 . (rc[sqf & avinc0]) . (stor[DV])
  avdv1 = avqf1 . (rc[sqf & avinc1]) . (stor[DV])
  avdv2 = avqf2 . (rc[sqf & avinc2]) . (stor[DV])
  avdv3 = avqf3 . (rc[sqf & avinc3]) . (stor[DV])

  vissg0 = (stor[SG]) . (rc[(stor[SEMSC0 & SEMVIS]) . po]) . (stor[R & NONPRIV & SC0])
  vissg1 = (stor[SG]) . (rc[(stor[SEMSC1 & SEMVIS]) . po]) . (stor[R & NONPRIV & SC1])
  vissg2 = (stor[SG]) . (rc[(stor[SEMSC2 & SEMVIS]) . po]) . (stor[R & NONPRIV & SC2])
  vissg3 = (stor[SG]) . (rc[(stor[SEMSC3 & SEMVIS]) . po]) . (stor[R & NONPRIV & SC3])

  viswg0 = (stor[WG]) . (rc[ssg & visinc0]) . vissg0
  viswg1 = (stor[WG]) . (rc[ssg & visinc1]) . vissg1
  viswg2 = (stor[WG]) . (rc[ssg & visinc2]) . vissg2
  viswg3 = (stor[WG]) . (rc[ssg & visinc3]) . vissg3

  visqf0 = (stor[QF]) . (rc[swg & visinc0]) . viswg0
  visqf1 = (stor[QF]) . (rc[swg & visinc1]) . viswg1
  visqf2 = (stor[QF]) . (rc[swg & visinc2]) . viswg2
  visqf3 = (stor[QF]) . (rc[swg & visinc3]) . viswg3

  visdv0 = (stor[DV]) . (rc[sqf & visinc0]) . visqf0
  visdv1 = (stor[DV]) . (rc[sqf & visinc1]) . visqf1
  visdv2 = (stor[DV]) . (rc[sqf & visinc2]) . visqf2
  visdv3 = (stor[DV]) . (rc[sqf & visinc3]) . visqf3

  vissg = vissg0 + vissg1 + vissg2 + vissg3
  viswg = viswg0 + viswg1 + viswg2 + viswg3
  visqf = visqf0 + visqf1 + visqf2 + visqf3
  visdv = visdv0 + visdv1 + visdv2 + visdv3

  sgvis = (rc[sref & po]) . (stor[R & NONPRIV])
  wgvis = sref & ssg & ((rc[schb . vissg]) . sgvis)
  qfvis = sref & swg & ((rc[schb . viswg]) . wgvis)
  dvvis = sref & sqf & ((rc[schb . visqf]) . qfvis)

  obsghb = ssg & ((stor[SG]) . asrf . (rc[po + schb]))
  obwghb = swg & ((stor[WG]) . asrf . (rc[po + schb]))
  obqfhb = sqf & ((stor[QF]) . asrf . (rc[po + schb]))
  obdvhb = (stor[DV]) . asrf . (rc[po + schb])

  avsghb = ssg & (obsghb + (avsg0 . ithb0) + (avsg1 . ithb1) + (avsg2 . ithb2) + (avsg3 . ithb3))
  avwghb = swg & (obwghb + (avwg0 . ithb0) + (avwg1 . ithb1) + (avwg2 . ithb2) + (avwg3 . ithb3))
  avqfhb = sqf & (obqfhb + (avqf0 . ithb0) + (avqf1 . ithb1) + (avqf2 . ithb2) + (avqf3 . ithb3))
  avdvhb = obdvhb + (avdv0 . ithb0) + (avdv1 . ithb1) + (avdv2 . ithb2) + (avdv3 . ithb3)

  myord1 = *((sref & schb) + (mutordatom & (rf + fr + co)) + ssw) . schb
  myord2 = hbsc . *((sref & hbsc) + (mutordatom & (rf + fr + co)) + ssw)

  locordh = sloc & (
    ((stor[R-W]) . (rc[myord1]) . ^ssw . (rc[myord2]) . (stor[R+W])) +
    ((stor[W]) . myord1 . (stor[AVDEVICE]) . myord2 . (stor[W-R])) +
    ((stor[W]) . myord1 . (stor[AVDEVICE]) . hhb . (stor[VISDEVICE]) . myord2 . (stor[R])))

  locordp = sref & po

  locordi = sloc & (NONPRIV->NONPRIV) & (
    ((stor[R-W]) . (schbsc + schbsca) . (stor[R+W])) +
    sref & (po + (mutordatom & (co + rf + fr)) +
      ((stor[W]) . (avsghb + avwghb + avqfhb + avdvhb) . (stor[W-R])) +
      ((stor[W]) . avsghb . vissg . sgvis . (stor[R])) +
      ((stor[W]) . avwghb . viswg . wgvis . (stor[R])) +
      ((stor[W]) . avqfhb . visqf . qfvis . (stor[R])) +
      ((stor[W]) . avdvhb . visdv . dvvis . (stor[R]))))

  locordd = (((stor[R-W]) . (^locordi) . (stor[W])) + ((stor[W]) . (*locordi) . (stor[W]) . locordi)) - sthd
  locord = locordh + ((rc[locordh]) . (locordp + locordd))

  dr = sloc - ((R-W)->(R-W)) - iden - rai[locord]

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

  // Same-reference accesses must have the same storage class
  no (sref & ((SC0->(SC1+SC2+SC3)) + (SC1->(SC0+SC2+SC3)) + (SC2->(SC0+SC1+SC3)) + (SC3->(SC0+SC1+SC2))))

  // ssw is per-thread
  no (((rc[sthd]) . ssw . (rc[sthd])) - ssw)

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
  no sthd & (((AVDEVICE+VISDEVICE)->(R+W+F+CBAR)) + ((R+W+F+CBAR)->(AVDEVICE+VISDEVICE)))

  // All acquire/release ops have one or more semantics storage classes
  ACQ+REL = SEMSC0+SEMSC1+SEMSC2+SEMSC3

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
  no (((X.W->X.W) & X.locord) - X.co)
  no (((X.W->X.W) & X.mutordatom) - (rai[X.co]))
  no (iden & (X.locord . (X.co + X.rf + X.fr)))
  is_acyclic[X.locord]
  is_acyclic[X.hhb]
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
