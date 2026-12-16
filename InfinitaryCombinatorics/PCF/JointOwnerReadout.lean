import InfinitaryCombinatorics.PCF.JointEscapes

/-!
# The upper paired product with a height escaping every owner bound
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{u}} {H : Point δ → Point δ → ℕ}
  {h : Point δ → ℕ}
  {M : Point δ → ℕ}
  {g : Point δ → ℕ}
  {P : Ideal (Point δ × ℕ)}
  {y : ℕ → Point δ → Cardinal.{u}} {A : Point δ → ℕ}
  {V' : Ideal (Point δ × ℕ)}

theorem CutRowData.joint_escape_top (hr : CutRowData k μ G C) (hp : P.IsProper)
    (hg : ∀ M : Point δ → ℕ, P.Eventually fun p => M (q p.1) < p.2) :
    HasTrueCofinality (frame (widthAssigned k R) (P.pushforward (pairOwner q))) (length τ) ↔
    HasTrueCofinality (frame (horizontalRow k 0)
      (P.pushforward fun p => q p.1)) (length τ) := by
  let r (p : Point δ × ℕ) := (p.1,aboveSlot R p.2 p.1)
  let t (j : Point δ) := (j,(0 : ℕ))
  have ha := rowArray_regular hr.aleph
  have hprog := rowArray_progressive hr.aleph hr.size
  have hi (y : Point δ × ℕ) : #(Point δ) < rowArray k y :=
    (hr.size y.1).trans (base_lt_horizontalRow k _ _)
  have h' (ξ) : P.Eventually fun p => (r (pairOwner q p) ∈ G ξ ↔ t (q p.1) ∈ G ξ) := by
    choose M hM using hr.system.block_agreement hr.aleph hr.size hr.vertical ξ
    apply P.eventually_mono (hg M)
    rintro ⟨l,n⟩ hn
    change M (q l) < n at hn
    cases n with
    | zero => exact (Nat.not_lt_zero _ hn).elim
    | succ n =>
      exact hM (q l) (q l) rfl (R+n) ((Nat.le_of_lt_succ hn).trans (Nat.le_add_left _ _))
  refine (hr.system.readout_iff ha hprog hprog (hp.pushforward _) r).trans
    (Iff.trans ?_ (hr.system.readout_iff ha hprog hi (hp.pushforward _) t).symm)
  constructor
  · intro h
    exact ⟨P.eventually_mono (P.eventually_and (h' τ) h.1) fun _ hx => hx.1.mp hx.2,
      fun ξ hξ => P.eventually_mono (P.eventually_and (h' ξ) (h.2 ξ hξ))
        fun _ hx ht => hx.2 (hx.1.mpr ht)⟩
  intro h
  exact ⟨P.eventually_mono (P.eventually_and (h' τ) h.1) fun _ hx => hx.1.mpr hx.2,
    fun ξ hξ => P.eventually_mono (P.eventually_and (h' ξ) (h.2 ξ hξ))
      fun _ hx ht => hx.2 (hx.1.mp ht)⟩

end InfinitaryCombinatorics.PCF
