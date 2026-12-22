import K4WeakCentreSource
import K4WeakCentreTarget

/-!
# The weak-centre no-go (class C), assembled

Source side (`K4WeakCentreSource`): the reflection `W` negating the complex span of the constraint plane in
the lasting sector fixes every point of `K` and commutes with `τ` (`W_fix_K`, `W_comm_tau`,
`W_invol`, `W_neg_plane`, `plane_in_lasting`).

Target side (`K4WeakCentreTarget`): every family block of the A2 table is odd under
`g = diag(1,1,1,-1,-1)` (`block_odd`), so a g-invariant block is zero (`block_invariant_zero`).

Bridge premise (explicit hypothesis, not derived): a tensor-valued construction `T` from native
data is natural, i.e. it intertwines the source action of `W` with the target action of `g`
(this is what a plane-respecting splitting-preserving bridge gives, K4_WEAK_CENTRE_NOGO).
Then any A2 block it outputs on W-fixed data is zero.

Draft for review; not admitted.
-/

namespace ToE.WNoGo

open ToE.A2Assembly ToE.HiggsStabiliser Matrix

/-- **Weak-centre no-go.** If `d` is fixed by the source action of `W`, `T` intertwines that
action with the target action of `g`, and `T d` is a family block of the A2 table, then
`T d = 0`. -/
theorem weak_centre_nogo {Data : Type*} (actW : Data → Data)
    (T : Data → Matrix (Fin 16) (Fin 15) ℂ)
    (hT : ∀ d, T (actW d) = cz G16 * T d * cz G15)
    (d : Data) (hd : actW d = d)
    (fam : Fin 4 → Family) (f g : Fin 3) (hA2 : T d = block fam f g) :
    T d = 0 := by
  have h : cz G16 * block fam f g * cz G15 = block fam f g := by
    rw [← hA2, ← hT, hd]
  rw [hA2]
  exact block_invariant_zero fam f g h

/-- The source-side facts used for `hd`: `W` fixes every point of `K` and commutes with `τ`. -/
theorem W_fixes_spine_data :
    (∀ x ∈ ToE.SpineJoin.K (Fin 4), W x = x) ∧
    (∀ x, W (ToE.SpineJoin.tau σ4 x) = ToE.SpineJoin.tau σ4 (W x)) ∧
    (∀ x, W (W x) = x) :=
  ⟨fun _ hx => W_fix_K hx, W_comm_tau, W_invol⟩

end ToE.WNoGo
