import InfinitaryCombinatorics.PCF.TerminalGateGraphs

/-!
# One stationary trace, one common floor, one genuine finite successor
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {x : CutFiber P} {m : CutFiber P → ℕ}
  {D : Set (Point δ)} {p : CutFiber P → ℕ → AddressBook δ}
  {p' : CutFiber (HighContact k E a) → ℕ → AddressBook δ}

  {T S : Set (Point δ)} {j : Point δ} {r b : ℕ} {X : Type u} {L : Ideal X}
  {z : X → Point δ × ℕ} {f : Point δ → ℕ} {ρ : Cardinal.{u}}

structure TerminalPlateau (G : Cardinal.{u} → Set (Point δ × ℕ)) (μ : Cardinal.{u})
    (T : Set (Point δ)) (r d : ℕ) : Prop where
  stationary : PcfProject.Stationary T
  terminal : ∀ j ∈ T, LabelScreen G μ (finStep μ (r+1)) (j,0)
  late : ∀ j ∈ T, ∀ n ≥ d, LabelScreen G μ (finStep μ (r+1)) (j,n+1)

theorem CutRowData.plateau (h : CutRowData k μ G C) (hd : δ.IsRegular)
    (hc : ∀ ξ < μ, ∃ j, ξ < k j)
    (hr : finStep μ (r+1) ∈ ReadingSet (horizontalRow k 0)
      ((pointNS hd h.uncountable).localize E)) :
    ∃ T ⊆ E, ∃ d, TerminalPlateau G μ T r d := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne h.uncountable.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr h.uncountable : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  obtain ⟨U,hU,he,ht⟩ := hr
  have hu (ξ) (hξ : ξ < μ) : U.Eventually (fun j => ξ < k j) := by
    obtain ⟨j,hj⟩ := hc ξ hξ
    exact he _ ⟨_,isClub_Ici j,fun t ht' hn => hn.1 (hj.trans_le (h.strict.monotone ht'))⟩
  let A := {j ∈ E | LabelScreen G μ (finStep μ (r+1)) (j,0)}
  have hA : U.Eventually A :=
    U.eventually_and (he _ ⟨_,IsClub.univ,fun _ _ hx => hx.1 hx.2⟩)
      ((h.top_screen (z := fun j => (j,0)) (mk_ord_toType δ).le hU.1 hu r).mp ht)
  have hs : PcfProject.Stationary A := by
    intro D hD
    by_contra hh
    have huD : U.Eventually D := he _ ⟨_,hD,fun _ hx hn => hn.1 hx⟩
    exact hU.1.not_eventually_of_forall_not
      (fun j hj => hh ⟨j,hj⟩) (U.eventually_and hA huD)
  obtain ⟨g,hg⟩ := h.gate r
  obtain ⟨d,T,hT,hs,hg'⟩ := exists_stationary_eqOn_const_of_small_codomain hcf hω g hs
  refine ⟨T,fun _ hj => (hT hj).1,d,hs,fun _ hj => (hT hj).2,?_⟩
  intro j hj n hn
  exact (hg j n ((show g j = d from hg' hj).trans_le hn)).mpr (hT hj).2

end InfinitaryCombinatorics.PCF
