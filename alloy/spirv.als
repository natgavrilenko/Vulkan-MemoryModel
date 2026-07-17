// Copyright (c) 2017-2026 Khronos Group. This work is licensed under a
// Creative Commons Attribution 4.0 International License; see
// http://creativecommons.org/licenses/by/4.0/

// Vulkan Memory Model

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
  equivalence[r, s]
  r in s -> s
}

// Set to relation, (the [_] operator in Herd)
fun stor[s : set E] : E -> E {
  s <: iden
}

// Reduce a transitive closure to immediately related events
fun imm[r : E -> E] : E -> E {
  r - (r . ^r)
}

// Reflexive closure (the ?-operator in Herd)
fun rc[r : E -> E] : E -> E {
  r + (E <: iden)
}

// Relation and inverse
fun rai[r : E -> E] : E -> E {
  r + ~r
}

// An event (instruction)
sig E {}

// An execution
sig Exec {
  EV : set E, // Everything
  W, R, F : set E, // Write, Read, Fence
  A, ACQ, REL : set E, // Atomic, Acquire, Release
  SC0, SC1, SC2 : set E, // Storage classes 0, 1, 2
  SC01, SC02, SC12 : set E, // Storage class unions
  SEMSC0, SEMSC1, SEMSC2 : set E, // Storage class semantics 0, 1, 2
  SEMSC01, SEMSC02, SEMSC12 : set E, // Storage class semantics intersections
  SCOPESG, SCOPEWG, SCOPEQF, SCOPEDEV : set E, // Subgroup, Workgroup, Queue Family, Device scopes
  SG, WG, QF, DV : set E, // Cumulative scopes, include all broader scopes
  CBAR : set E, // Control Barrier
  RFINIT : set E, // Reads that read-from the initial value
  SEMAV, SEMVIS : set E, // Availability and Visibility semantics
  AVDEVICE, VISDEVICE : set E, // Availability and Visibility operations by host
  NONPRIV : set E, // Non-Private memory access

  // Relations statically defined by a program
  sthd : E -> E, // Same thread
  immpo : E -> E, // Program order, only immediate neighbors
  ssg, swg, sqf : E -> E, // Same Subgroup, Workgroup, or Queue Family
  ssw : E -> E, // System-Synchronizes-With by host
  scbarinst : E -> E, // Same Control Barrier dynamic instance
  pgmsloc : E -> E, // Same location specified in program source (see also sloc)
  pgmsref : E -> E, // Same reference specified in program source (see also sref)
  chains : E -> E, // Controls whether availability-visibility chains are supported,
                   // equals to EV -> EV (if chains are supported) or stor[EV] (if not)

  // Derived static relations
  po : E -> E, // Program Order (^immpo)
  sc2sem, sem2sc : E -> E, // Mappings (SC -> SEM) and (SEM -> SC)
  inscope : E -> E, // Events in each other's memory scope
  mutordatom : E -> E, // Mutually ordered atomics (same location and inscope)
  sloc : E -> E, // Same location (transitive closure of pgmsloc)
  sref : E -> E, // Same reference (transitive closure of pgmsref, subset of sloc)

  // Dynamic relations established at runtime
  co : E -> E, // Coherence Order (partial order of writes to the same location)
  rf : E -> E, // Read-From
  fr : E -> E, // From-Read
  asmo : E -> E, // Atomic Scoped Modification Order
  asrf : E -> E, // Atomic Scoped Reads-From
  ascom : E -> E, // Atomic Scoped Communication (co, rf, or fr)
  rs : E -> E, // Release Sequence
  swra : E -> E, // Synchronizes-With via Release-Acquire atomics
  swbar : E -> E, // Synchronizes-With via Control Barriers
  sw : E -> E, // Synchronizes-With
  ithb0, ithb1, ithb2 : E -> E, // Inter-Thread-Happens-Before for storage class 0, 1, 2
  ithb01, ithb02, ithb12 : E -> E, // Inter-Thread-Happens-Before mapping two storage classes
  schb, schbsc, schbsca : E -> E, // Mapping between storage class and the ithb instance
  hhb : E -> E, // Host-Happens-Before (in the host's memory model)
  hb : E -> E, // Happens-Before

  // Availability and visibility chains via SEMAV and SEMVIS (for each storage class)
  avinc0, avinc1, avinc2 : E -> E, // Availability Increment
  visinc0, visinc1, visinc2 : E -> E, // Visibility Increment
  avsg0, avsg1, avsg2 : E -> E, // Availability chain in Subgroup scope
  avwg0, avwg1, avwg2 : E -> E, // Availability chain in Workgroup scope
  avqf0, avqf1, avqf2 : E -> E, // Availability chain in Queue Family scope
  avdv0, avdv1, avdv2 : E -> E, // Availability chain in Device scope
  vissg0, vissg1, vissg2 : E -> E, // Visibility chain in Subgroup scope
  viswg0, viswg1, viswg2 : E -> E, // Visibility chain in Workgroup scope
  visqf0, visqf1, visqf2 : E -> E, // Visibility chain in Queue Family scope
  visdv0, visdv1, visdv2 : E -> E, // Visibility chain in Device scope

  // Generic availability-visibility chains (for each scope)
  vissg, viswg, visqf, visdv : E -> E, // Visibility chain (union of storage class instances)
  sgvis, wgvis, qfvis, dvvis : E -> E, // Visibility chain suffix (via repeated same-location read)
  obsghb, obwghb, obqfhb, obdvhb : E -> E, // Observation-Happens-Before via atomic Read-From
  avsghb, avwghb, avqfhb, avdvhb : E -> E, // Available-Happens-Before,
                                           // maps an availability chain to the ithb instance

  // Location-Ordered, orders accesses to the same location
  locordh : E -> E, // Host-Device synchronization
  locordp : E -> E, // Private accesses (thread-local)
  locordi : E -> E, // Inter-thread (same dispatch)
  locordd : E -> E, // Device (same dispatch, partial transitive closure of locordi)
  locord : E -> E, // Location-Ordered (combines the paths above)

  dr : E -> E, // Data-Race
} {

  // Base relations

  // Events are either Reads, Writes, Fences, Barriers or AVDEVICE/VISDEVICE operations
  EV = R + W + F + CBAR + AVDEVICE + VISDEVICE

  // Memory accesses are disjoint from Fences and Barriers
  // NOTE: Some CBARs are Fences
  no ((R + W) & (F + CBAR))

  // Program Order is a transitive closure of immpo
  po = ^immpo

  // Program Order is acyclic
  is_acyclic[po]

  // Program Order relates everything in a thread
  (sthd - iden) = rai[po]

  // Same-Location is the transitive closure of the immediate pgmsloc
  // and its inverse plus the identity relation over Reads and Writes
  sloc = ^(rai[pgmsloc]) + stor[R + W]

  // Same-Location is an equivalence relation over Reads and Writes
  is_equivalence[sloc, R + W]

  // Same-Reference is the transitive closure of the immediate pgmsref
  // and its inverse plus the identity relation over Reads and Writes,
  // restricted to Same-Location
  sref = sloc & (^(rai[pgmsref]) + stor[R + W])

  // Inclusion of Thread, Subgroup, Workgroup, and Queue Family
  sthd in ssg
  ssg in swg
  swg in sqf

  // Same-Scope relations are equivalence relations
  is_equivalence[sthd, EV]
  is_equivalence[ssg, EV]
  is_equivalence[swg, EV]
  is_equivalence[sqf, EV]

  // Read-From maps writes to same-location reads that don't read initial value
  rf in (W -> (R - RFINIT)) & (sloc - iden)

  // Read-From is one-to-one
  rf . ~rf in iden

  // Only Reads may read from the initial value
  RFINIT in R

  // All reads must read from some write or from the initial value,
  // the size of rf and RFINIT must be equal to the size of R
  #(rf + (stor[RFINIT])) = #R

  // Coherence Order relates writes to the same location
  co in sloc & (W -> W)

  // Coherence Order is strict partial order
  strict_partial_order[co]

  // From-Read (aka reads-before) are read-write pairs where the read reads a
  // value before the write in coherence order, reads from initial value are
  // related by From-Read to all same-location stores
  fr = (~rf . co) + (sloc & (RFINIT -> W)) - iden

  // Read-Modify-Write is Atomic
  (R & W) in A

  // Atomics are reads and writes, not fences
  A in R + W

  // Acquire can be used on atomic reads or fences
  ACQ in ((R & A) + F)

  // Releases can be used on atomic writes or fences
  REL in ((W & A) + F)

  // Fences must be release or acquire
  F in (ACQ + REL)

  // Non-Private can be used only for memory accesses
  NONPRIV in R + W

  // Atomic operations are always Non-Private
  A in NONPRIV

  // Availability Semantics requires Release memory order
  // Visibility Semantics requires Acquire memory order
  SEMAV in REL
  SEMVIS in ACQ

  // AVDEVICE and VISDEVICE are special host operations that are not memory
  // accesses or fences; they are distinct operations
  no (AVDEVICE + VISDEVICE) & (R + W + F + CBAR)
  no AVDEVICE & VISDEVICE

  // Same control barrier instance is an equivalence relation
  is_equivalence[scbarinst, CBAR]

  // No pair of the same control barrier instance can be in the same thread
  no scbarinst & rai[po]

  // Control barrier instances must have the same program order in all threads
  no (scbarinst & (po . scbarinst . po))

  // The same control barrier instance must have same scope and semantics
  no scbarinst & (SCOPEDEV -> (EV - SCOPEDEV))
  no scbarinst & (SCOPEQF -> (EV - SCOPEQF))
  no scbarinst & (SCOPEWG -> (EV - SCOPEWG))
  no scbarinst & (SCOPESG -> (EV - SCOPESG))
  no scbarinst & (ACQ -> (EV - ACQ))
  no scbarinst & (REL -> (EV - REL))
  no scbarinst & (SEMSC0 -> (EV - SEMSC0))
  no scbarinst & (SEMSC1 -> (EV - SEMSC1))
  no scbarinst & (SEMSC2 -> (EV - SEMSC2))

  // Each memory access must have a single storage class
  SC0 + SC1 + SC2 = R + W
  no (SC0 & SC1) + (SC0 & SC2) + (SC1 & SC2)

  // Acquire and Release memory order requires non-empty storage class semantics
  // and vice versa
  ACQ + REL = SEMSC0 + SEMSC1 + SEMSC2

  // Atomics and fences have a single scope
  A + F + CBAR in SCOPESG + SCOPEWG + SCOPEQF + SCOPEDEV
  no SCOPEQF & SCOPEDEV
  no SCOPEWG & SCOPEDEV
  no SCOPESG & SCOPEDEV
  no SCOPEWG & SCOPEQF
  no SCOPESG & SCOPEQF
  no SCOPESG & SCOPEWG

  // Same-reference accesses have the same storage class
  sref in (SC0 -> SC0) + (SC1 -> SC1) + (SC2 -> SC2)

  // System-Synchronizes-With is acyclic and synchronizes all events in a thread
  no (sthd . ssw) + (ssw . sthd) - ssw
  is_acyclic[ssw]

  // Derived relations

  DV = SCOPEDEV
  QF = DV + SCOPEQF
  WG = QF + SCOPEWG
  SG = WG + SCOPESG

  SC01 = SC0 + SC1
  SC02 = SC0 + SC2
  SC12 = SC1 + SC2

  SEMSC01 = SEMSC0 & SEMSC1
  SEMSC02 = SEMSC0 & SEMSC2
  SEMSC12 = SEMSC1 & SEMSC2

  sc2sem = (SC0 -> SEMSC0) + (SC1 -> SEMSC1) + (SC2 -> SEMSC2)
  sem2sc = (SEMSC0 -> SC0) + (SEMSC1 -> SC1) + (SEMSC2 -> SC2)

  inscope = (DV -> DV) + (sqf & (QF -> QF)) + (swg & (WG -> WG)) + (ssg & (SG -> SG))
  mutordatom = (sref & (A -> A) & inscope) - iden
  asrf = rf & mutordatom
  asmo = co & mutordatom

  rs = (stor[REL]) . (rc[(stor[F]) . (po & sem2sc)]) . (stor[W & A]) . *((imm[asmo]) . (stor[R & W]))
  swra = rs . asrf . (rc[(po & sc2sem) . (stor[F])]) . (stor[ACQ])
  swbar = (stor[REL & F]) . (rc[po]) . ((scbarinst & inscope) - iden) . (rc[po]) . (stor[ACQ & F])
  sw = inscope & (swra + swbar)

  ithb0 = ^(ssw +
    (stor[SEMSC0]) . sw . (stor[SEMSC0]) +
    (stor[(NONPRIV & SC0) + SEMSC0]) . po . (stor[REL & SEMSC0]) +
    (stor[ACQ & SEMSC0]) . po . (stor[(NONPRIV & SC0) + SEMSC0]))

  ithb1 = ^(ssw +
    (stor[SEMSC1]) . sw . (stor[SEMSC1]) +
    (stor[(NONPRIV & SC1) + SEMSC1]) . po . (stor[REL & SEMSC1]) +
    (stor[ACQ & SEMSC1]) . po . (stor[(NONPRIV & SC1) + SEMSC1]))

  ithb2 = ^(ssw +
    (stor[SEMSC2]) . sw . (stor[SEMSC2]) +
    (stor[(NONPRIV & SC2) + SEMSC2]) . po . (stor[REL & SEMSC2]) +
    (stor[ACQ & SEMSC2]) . po . (stor[(NONPRIV & SC2) + SEMSC2]))

  ithb01 = ^(ssw +
     (stor[SEMSC01]) . sw . (stor[SEMSC01]) +
     (stor[(NONPRIV & SC01) + SEMSC01]) . po . (stor[REL & SEMSC01]) +
     (stor[ACQ & SEMSC01]) . po . (stor[(NONPRIV & SC01) + SEMSC01]))

  ithb02 = ^(ssw +
     (stor[SEMSC02]) . sw . (stor[SEMSC02]) +
     (stor[(NONPRIV & SC02) + SEMSC02]) . po . (stor[REL & SEMSC02]) +
     (stor[ACQ & SEMSC02]) . po . (stor[(NONPRIV & SC02) + SEMSC02]))

  ithb12 = ^(ssw +
     (stor[SEMSC12]) . sw . (stor[SEMSC12]) +
     (stor[(NONPRIV & SC12) + SEMSC12]) . po . (stor[REL & SEMSC12]) +
     (stor[ACQ & SEMSC12]) . po . (stor[(NONPRIV & SC12) + SEMSC12]))

  schb = ((stor[SC0]) . ithb0) + ((stor[SC1]) . ithb1) + ((stor[SC2]) . ithb2)
  schbsc = (ithb0 & (SC0 -> SC0)) + (ithb1 & (SC1 -> SC1)) + (ithb2 & (SC2 -> SC2))
  schbsca = (ithb01 & ((SC0 -> SC1) + (SC1 -> SC0))) +
            (ithb02 & ((SC0 -> SC2) + (SC2 -> SC0))) +
            (ithb12 & ((SC1 -> SC2) + (SC2 -> SC1)))

  avinc0 = (chains & ithb0) . (stor[SEMAV & SEMSC0])
  avinc1 = (chains & ithb1) . (stor[SEMAV & SEMSC1])
  avinc2 = (chains & ithb2) . (stor[SEMAV & SEMSC2])

  visinc0 = (stor[SEMVIS & SEMSC0]) . (chains & ithb0)
  visinc1 = (stor[SEMVIS & SEMSC1]) . (chains & ithb1)
  visinc2 = (stor[SEMVIS & SEMSC2]) . (chains & ithb2)

  avsg0 = (stor[W & NONPRIV & SC0]) . (rc[po . (stor[SEMSC0 & SEMAV])]) . (stor[SG])
  avsg1 = (stor[W & NONPRIV & SC1]) . (rc[po . (stor[SEMSC1 & SEMAV])]) . (stor[SG])
  avsg2 = (stor[W & NONPRIV & SC2]) . (rc[po . (stor[SEMSC2 & SEMAV])]) . (stor[SG])

  avwg0 = avsg0 . (rc[ssg & avinc0]) . (stor[WG])
  avwg1 = avsg1 . (rc[ssg & avinc1]) . (stor[WG])
  avwg2 = avsg2 . (rc[ssg & avinc2]) . (stor[WG])

  avqf0 = avwg0 . (rc[swg & avinc0]) . (stor[QF])
  avqf1 = avwg1 . (rc[swg & avinc1]) . (stor[QF])
  avqf2 = avwg2 . (rc[swg & avinc2]) . (stor[QF])

  avdv0 = avqf0 . (rc[sqf & avinc0]) . (stor[DV])
  avdv1 = avqf1 . (rc[sqf & avinc1]) . (stor[DV])
  avdv2 = avqf2 . (rc[sqf & avinc2]) . (stor[DV])

  vissg0 = (stor[SG]) . (rc[(stor[SEMSC0 & SEMVIS]) . po]) . (stor[R & NONPRIV & SC0])
  vissg1 = (stor[SG]) . (rc[(stor[SEMSC1 & SEMVIS]) . po]) . (stor[R & NONPRIV & SC1])
  vissg2 = (stor[SG]) . (rc[(stor[SEMSC2 & SEMVIS]) . po]) . (stor[R & NONPRIV & SC2])

  viswg0 = (stor[WG]) . (rc[ssg & visinc0]) . vissg0
  viswg1 = (stor[WG]) . (rc[ssg & visinc1]) . vissg1
  viswg2 = (stor[WG]) . (rc[ssg & visinc2]) . vissg2

  visqf0 = (stor[QF]) . (rc[swg & visinc0]) . viswg0
  visqf1 = (stor[QF]) . (rc[swg & visinc1]) . viswg1
  visqf2 = (stor[QF]) . (rc[swg & visinc2]) . viswg2

  visdv0 = (stor[DV]) . (rc[sqf & visinc0]) . visqf0
  visdv1 = (stor[DV]) . (rc[sqf & visinc1]) . visqf1
  visdv2 = (stor[DV]) . (rc[sqf & visinc2]) . visqf2

  vissg = vissg0 + vissg1 + vissg2
  viswg = viswg0 + viswg1 + viswg2
  visqf = visqf0 + visqf1 + visqf2
  visdv = visdv0 + visdv1 + visdv2

  sgvis = (rc[sref & po]) . (stor[R & NONPRIV])
  wgvis = sref & ssg & ((rc[schb . vissg]) . sgvis)
  qfvis = sref & swg & ((rc[schb . viswg]) . wgvis)
  dvvis = sref & sqf & ((rc[schb . visqf]) . qfvis)

  obsghb = ssg & ((stor[SG]) . asrf . (rc[po + schb]))
  obwghb = swg & ((stor[WG]) . asrf . (rc[po + schb]))
  obqfhb = sqf & ((stor[QF]) . asrf . (rc[po + schb]))
  obdvhb = (stor[DV]) . asrf . (rc[po + schb])

  avsghb = ssg & (obsghb + (avsg0 . ithb0) + (avsg1 . ithb1) + (avsg2 . ithb2))
  avwghb = swg & (obwghb + (avwg0 . ithb0) + (avwg1 . ithb1) + (avwg2 . ithb2))
  avqfhb = sqf & (obqfhb + (avqf0 . ithb0) + (avqf1 . ithb1) + (avqf2 . ithb2))
  avdvhb = obdvhb + (avdv0 . ithb0) + (avdv1 . ithb1) + (avdv2 . ithb2)

  ascom = mutordatom & (co + rf + fr)
  hb = ^(ssw + schbsc + schbsca + ascom)
  hhb = (rc[hb]) . ssw . (rc[hb])

  locordh = sloc & (
    ((stor[R - W]) . hhb . (stor[R + W])) +
    ((stor[W]) . hhb . (stor[AVDEVICE]) . hhb . (stor[W - R])) +
    ((stor[W]) . hhb . (stor[AVDEVICE]) . (po + hhb) . (stor[VISDEVICE]) . hhb . (stor[R])))

  locordp = sref & po

  locordi = sloc & (NONPRIV -> NONPRIV) & (
    ((stor[R - W]) . (schbsc + schbsca) . (stor[R + W])) +
    sref & (po + ascom +
      ((stor[W]) . (avsghb + avwghb + avqfhb + avdvhb) . (stor[W - R])) +
      ((stor[W]) . avsghb . vissg . sgvis . (stor[R])) +
      ((stor[W]) . avwghb . viswg . wgvis . (stor[R])) +
      ((stor[W]) . avqfhb . visqf . qfvis . (stor[R])) +
      ((stor[W]) . avdvhb . visdv . dvvis . (stor[R]))))

  locordd = ((stor[R - W]) . (^locordi) . (stor[W])) +
            (*((stor[W]) . locordi) . (stor[W]) . locordi) - sthd

  locord = locordh + ((rc[locordh]) . (locordp + locordd))

  dr = sloc - ((R - W) -> (R - W)) - iden - rai[locord]
}

pred consistent[X:Exec] {
  no (((X.W -> X.W) & X.mutordatom) - (rai[X.co]))
  no (((X.W -> X.W) & X.locord) - X.co)
  no (iden & (X.locord . (X.co + X.rf + X.fr)))
  is_acyclic[X.locord]
}

pred racefree[X:Exec] {
  no X.dr
}

pred locordcomplete[X:Exec] {
  // In a race-free program, any reads and writes at the same location must
  // be ordered by locord or mutordatom
  rai[X.locord] + X.mutordatom - ((X.R - X.W) -> (X.R - X.W)) =
    X.sloc - iden - ((X.R - X.W) -> (X.R - X.W))
}

// Asserts that should be true for all executions:

// If (consistent && racefree) then locordcomplete
assert AssertLocordComplete1 { all X : Exec | !(racefree[X] && consistent[X]) || locordcomplete[X] }

// If (locordcomplete && consistent) then racefree
assert AssertLocordComplete2 { all X : Exec | !(locordcomplete[X] && consistent[X]) || racefree[X] }

// An event cannot synchronize-with itself
assert AssertNoSwSelf { all X : Exec | !consistent[X] || no ((X.sw) & iden) }
