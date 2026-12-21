import Step8TableBridge
import Step8SparseTableCertificate
import Mathlib.Tactic.FinCases

/-!
Instantiation of `Step8TableBridge.table_condition` for the P17 Higgs table (8 Dec 2026):
for every colour generator and for electric charge, in both orientations and all four sectors,
pad X * Q = Q * conj X as a matrix identity over any commutative star ring with `star I = -I`
(on the host: `R = ℂ`, `I = Complex.I`, where `entryMatrix` is the admitted one).
The finite facts (`consistentB`, `cert`) are kernel `decide`.
-/

namespace Step8TableInstance
open Step8TableBridge Step8SparseTable

def toLE (e : Ent) : LE15 := ⟨⟨e.r % 15, Nat.mod_lt _ (by decide)⟩, ⟨e.c % 15, Nat.mod_lt _ (by decide)⟩, e.re, e.im⟩

def gen (h : Nat) : List LE15 := (gens.getD h []).map toLE
def charge : List LE15 := (scaled 3 (gens.getD 10 []) ++ gens.getD 11 []).map toLE

def srcF (t : Nat) : Nat := source.getD t 0
def secF (t : Nat) : Nat := sector.getD t 9
def sgnF (t : Nat) : Int := sgn.getD t 0

/-- row lookup for orientation o, sector s -/
def rho (o s : Nat) : RowLook := fun r =>
  if o = 0 then
    (if r.val = 12 ∨ secF r.val ≠ s then none
     else some (⟨srcF r.val % 15, Nat.mod_lt _ (by decide)⟩, sgnF r.val))
  else
    ((List.range 16).find? fun t => t ≠ 0 ∧ t ≠ 12 ∧ secF t = s ∧ srcF t + 1 = r.val).map
      fun t => (⟨(t - 1) % 15, Nat.mod_lt _ (by decide)⟩, sgnF t)

/-- column lookup for orientation o, sector s -/
def kappa (o s : Nat) : ColLook := fun c =>
  if o = 0 then
    ((List.range 16).find? fun t => t ≠ 12 ∧ secF t = s ∧ srcF t = c.val).map
      fun t => (⟨t % 16, Nat.mod_lt _ (by decide)⟩, sgnF t)
  else
    (if c.val + 1 = 12 ∨ secF (c.val + 1) ≠ s then none
     else some (⟨(srcF (c.val + 1) + 1) % 16, Nat.mod_lt _ (by decide)⟩, sgnF (c.val + 1)))

def allOK (L : List LE15) : Bool :=
  [0, 1].all fun o => [0, 1, 2, 3].all fun s => consistentB (rho o s) (kappa o s) && cert L (rho o s) (kappa o s)

set_option maxHeartbeats 2000000 in
theorem colour0_ok : allOK (gen 0) = true := by decide
set_option maxHeartbeats 2000000 in
theorem colour1_ok : allOK (gen 1) = true := by decide
set_option maxHeartbeats 2000000 in
theorem colour2_ok : allOK (gen 2) = true := by decide
set_option maxHeartbeats 2000000 in
theorem colour3_ok : allOK (gen 3) = true := by decide
set_option maxHeartbeats 2000000 in
theorem colour4_ok : allOK (gen 4) = true := by decide
set_option maxHeartbeats 2000000 in
theorem colour5_ok : allOK (gen 5) = true := by decide
set_option maxHeartbeats 2000000 in
theorem colour6_ok : allOK (gen 6) = true := by decide
set_option maxHeartbeats 2000000 in
theorem colour7_ok : allOK (gen 7) = true := by decide
theorem charge_ok : allOK charge = true := by decide

/-- matrix form: every orientation and sector -/
theorem fixed_of_allOK {R : Type*} [CommRing R] [StarRing R] (I : R) (hI : star I = -I)
    (L : List LE15) (hL : allOK L = true) (o s : Nat) (ho : o ∈ [0, 1]) (hs : s ∈ [0, 1, 2, 3]) :
    pad ((L.map (entryMatrix I)).sum) * tableMat (rho o s) =
      tableMat (rho o s) * ((L.map (entryMatrix I)).sum).map star := by
  simp only [allOK, List.all_eq_true, Bool.and_eq_true] at hL
  obtain ⟨h1, h2⟩ := hL o ho s hs
  exact table_condition I hI L (rho o s) (kappa o s) h1 h2

theorem colour_table_fixed {R : Type*} [CommRing R] [StarRing R] (I : R) (hI : star I = -I)
    (h : Fin 8) (o s : Nat) (ho : o ∈ [0, 1]) (hs : s ∈ [0, 1, 2, 3]) :
    pad (((gen h.val).map (entryMatrix I)).sum) * tableMat (rho o s) =
      tableMat (rho o s) * (((gen h.val).map (entryMatrix I)).sum).map star := by
  apply fixed_of_allOK I hI _ _ o s ho hs
  fin_cases h
  · exact colour0_ok
  · exact colour1_ok
  · exact colour2_ok
  · exact colour3_ok
  · exact colour4_ok
  · exact colour5_ok
  · exact colour6_ok
  · exact colour7_ok

theorem charge_table_fixed {R : Type*} [CommRing R] [StarRing R] (I : R) (hI : star I = -I)
    (o s : Nat) (ho : o ∈ [0, 1]) (hs : s ∈ [0, 1, 2, 3]) :
    pad ((charge.map (entryMatrix I)).sum) * tableMat (rho o s) =
      tableMat (rho o s) * ((charge.map (entryMatrix I)).sum).map star :=
  fixed_of_allOK I hI _ charge_ok o s ho hs

#print axioms colour_table_fixed
#print axioms charge_table_fixed
#print axioms colour0_ok
#print axioms colour7_ok
#print axioms charge_ok

/-! ## Compensated Cartan moves: T3 (X_10) and hypercharge (X_11) with a multiplet phase -/

/-- the five Standard Model multiplets as blocks of the 15 matter states -/
def block : List Nat := [0,0,1,1,0,1,1,1,1,2,3,3,4,4,4]

/-- diagonal phase generator i * diag(b_block) as a sparse list -/
def phaseList (b : List Int) : List LE15 :=
  (List.finRange 15).map fun i => ⟨i, i, 0, b.getD (block.getD i.val 0) 0⟩

/-- the phase commutes with a generator iff every off-diagonal entry joins equal phases -/
def commutesB (b : List Int) (L : List LE15) : Bool :=
  L.all fun e => b.getD (block.getD e.row.val 0) 0 == b.getD (block.getD e.col.val 0) 0

def bT3 : List Int := [2, -1, -2, 1, 0]
def bY : List Int := [-6, 3, 6, -3, 0]

set_option maxHeartbeats 2000000 in
theorem phases_commute_with_all_generators :
    (List.range 12).all (fun h => commutesB bT3 (gen h) && commutesB bY (gen h)) = true := by decide

set_option maxHeartbeats 2000000 in
theorem t3_compensated_ok : allOK (gen 10 ++ phaseList bT3) = true := by decide
set_option maxHeartbeats 2000000 in
theorem y_compensated_ok : allOK (gen 11 ++ phaseList bY) = true := by decide

theorem t3_compensated_table_fixed {R : Type*} [CommRing R] [StarRing R] (I : R) (hI : star I = -I)
    (o s : Nat) (ho : o ∈ [0, 1]) (hs : s ∈ [0, 1, 2, 3]) :
    pad (((gen 10 ++ phaseList bT3).map (entryMatrix I)).sum) * tableMat (rho o s) =
      tableMat (rho o s) * (((gen 10 ++ phaseList bT3).map (entryMatrix I)).sum).map star :=
  fixed_of_allOK I hI _ t3_compensated_ok o s ho hs

theorem y_compensated_table_fixed {R : Type*} [CommRing R] [StarRing R] (I : R) (hI : star I = -I)
    (o s : Nat) (ho : o ∈ [0, 1]) (hs : s ∈ [0, 1, 2, 3]) :
    pad (((gen 11 ++ phaseList bY).map (entryMatrix I)).sum) * tableMat (rho o s) =
      tableMat (rho o s) * (((gen 11 ++ phaseList bY).map (entryMatrix I)).sum).map star :=
  fixed_of_allOK I hI _ y_compensated_ok o s ho hs

#print axioms t3_compensated_table_fixed
#print axioms y_compensated_table_fixed
#print axioms phases_commute_with_all_generators
#print axioms t3_compensated_ok
#print axioms y_compensated_ok

/-! ## Singlet piece: row 0 of orientation 0 (sector 0), kept with coefficient 1 in the corrected table -/

def rhoSing : RowLook := fun r => if r.val = 0 then rho 0 0 r else none
def kappaSing : ColLook := fun c =>
  match kappa 0 0 c with
  | some (k, σ) => if k.val = 0 then some (k, σ) else none
  | none => none

def singOK (L : List LE15) : Bool := consistentB rhoSing kappaSing && cert L rhoSing kappaSing

set_option maxHeartbeats 2000000 in
theorem singlet_ok :
    ((List.range 8).all fun h => singOK (gen h)) && singOK charge &&
      singOK (gen 10 ++ phaseList bT3) && singOK (gen 11 ++ phaseList bY) = true := by decide

theorem singlet_table_fixed {R : Type*} [CommRing R] [StarRing R] (I : R) (hI : star I = -I)
    (L : List LE15) (h : singOK L = true) :
    pad ((L.map (entryMatrix I)).sum) * tableMat rhoSing =
      tableMat rhoSing * ((L.map (entryMatrix I)).sum).map star := by
  simp only [singOK, Bool.and_eq_true] at h
  exact table_condition I hI L rhoSing kappaSing h.1 h.2

#print axioms singlet_ok
#print axioms singlet_table_fixed
end Step8TableInstance
