import InfinitaryCombinatorics.PCF.StationSlices

/-!
# Witness arbitrarily high pure codes on arbitrary stationary subtraces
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

theorem AboveGlobalOmega.pure_slice {hd : δ.IsRegular}
    (h : CutRowData k μ G C) (p₀ : AboveGlobalOmega k μ E hd h.uncountable)
    (hc : ∀ ξ < μ, ∃ j, ξ < k j)
    (ht : T ⊆ E) (hs : PcfProject.Stationary T) (a b : ℕ) :
    ∃ S ⊆ T, PcfProject.Stationary S ∧ ∃ n ≥ a, ∃ r, b ≤ r ∧ r ≤ n ∧
      ∀ j ∈ S, LabelScreen G μ (finStep μ (r+1)) (j,n+1) := by
  obtain ⟨A,hA,ha,d,he⟩ := p₀.refine h ht hs b
  let n := max a d
  let J := (pointNS hd h.uncountable).localize A
  obtain ⟨V,hV,hj⟩ := exists_ultrafilterDual_ideal_extending J
    (global_trace_proper hd h.uncountable ha)
  obtain ⟨τ,_,ht'⟩ := (h.reading (n+1)).realize hV
  have ht'' : τ ∈ ReadingSet (horizontalRow k (n+1)) J := ⟨V,hV,hj,ht'⟩
  obtain ⟨r,hr,rfl⟩ := (h.source_band hd hc ht'').2
  let S := {j ∈ A | LabelScreen G μ (finStep μ (r+1)) (j,n+1)}
  have hx : V.Eventually S :=
    V.eventually_and (hj _ ⟨_,IsClub.univ,fun _ _ hh => hh.1 hh.2⟩)
      ((h.top_screen (z := fun j => (j,n+1)) (mk_ord_toType δ).le hV.1
        (fun _ h' => hj _ (h.trace_cofinal hd hc A _ h')) r).mp ht')
  have hS : PcfProject.Stationary S := by
    intro D hD
    by_contra hh
    have hD' : V.Eventually D := hj _ ⟨_,hD,fun _ hz hn => hn.1 hz⟩
    exact hV.1.not_eventually_of_forall_not (fun j hz => hh ⟨j,hz⟩) (V.eventually_and hx hD')
  have hb : b ≤ r := by
    obtain ⟨j,hj⟩ := stationary_nonempty hS
    exact le_of_not_gt fun hl => he j hj.1 n (le_max_right _ _) r hl hj.2.1
  exact ⟨S,fun _ hj => hA hj.1,hS,n,le_max_left _ _,r,hb,hr,fun _ hj => hj.2⟩

end InfinitaryCombinatorics.PCF
