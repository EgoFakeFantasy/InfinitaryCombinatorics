import InfinitaryCombinatorics.PCF.PlateauLocalOptions

/-!
# Either a genuine finite plateau or all terminal readings exceed the omega block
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

def AboveGlobalOmega (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u}) (E : Set (Point δ))
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) : Prop :=
  ∀ τ ∈ ReadingSet (horizontalRow k 0) ((pointNS hd hu).localize E), omegaStep μ < τ

theorem CutRowData.top_alternatives (h : CutRowData k μ G C) (hd : δ.IsRegular)
    (hc : ∀ ξ < μ, ∃ j, ξ < k j) (E : Set (Point δ)) :
    (∃ T ⊆ E, ∃ r d, TerminalPlateau G μ T r d) ∨ AboveGlobalOmega k μ E hd h.uncountable := by
  by_cases he : ∃ r, finStep μ (r+1) ∈ ReadingSet (horizontalRow k 0)
      ((pointNS hd h.uncountable).localize E)
  · obtain ⟨r,hr⟩ := he
    obtain ⟨T,hT,d,q⟩ := h.plateau hd hc hr
    exact Or.inl ⟨T,hT,r,d,q⟩
  right
  rintro τ hh
  obtain ⟨V,hV,hs,ht⟩ := hh
  choose f _ h' using fun m => (h.reading m).realize hV
  have hE : V.Eventually E := hs _ ⟨_,IsClub.univ,fun _ _ hh => hh.1 hh.2⟩
  have hv : GlobalScoreLaw k E V f :=
    ⟨hV,hE,fun _ hD => hs _ ⟨_,hD,fun _ hj hh => hh.1 hj⟩,h'⟩
  have hl : μ < τ := unique_tcf _ (h' 0) ht ▸ hv.above h h.singular hc 0
  refine lt_of_le_of_ne (le_of_not_gt ?_) fun eq =>
    (omegaStep_singular h.singular.aleph0_le).not_isRegular
      (eq.symm ▸ true_length_regular (h.reading 0).regular hV.1 ht)
  intro hh'
  obtain ⟨m,hm⟩ := below_omegaStep hh'
  obtain ⟨r,rfl⟩ := mem_finStep_interval hl hm.le
  exact he ⟨r.val,V,hV,hs,ht⟩

end InfinitaryCombinatorics.PCF
