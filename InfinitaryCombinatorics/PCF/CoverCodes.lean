import InfinitaryCombinatorics.PCF.Matching

/-! Coordinate coding and conversion to exact unions. -/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X Y : Type u} {a : I → Cardinal.{u}} {J : Ideal I}
  {μ σ κ ρ L : Cardinal.{u}} {g : Section a}

/-- Retain the strict budget when coding the actual factors.
The number of codes can depend on the target. -/
theorem cover_codes_strict {V : Set Y} (h : CoverBound V κ κ σ #V) :
    ∃ P : Y → Set Y, (∀ y, #(P y) ≤ κ) ∧
      ∀ S : Set Y, #S ≤ κ → ∃ F : Set Y, #F < σ ∧
        ∀ x ∈ S, x ∈ V → ∃ y ∈ F, y ∈ V ∧ x ∈ P y := by
  classical
  obtain ⟨B,hb,hb',hc⟩ := h
  obtain ⟨e⟩ := (show Nonempty (B ↪ V) from hb)
  let c (b : B) := (e b).val
  have hin : Function.Injective c := fun _ _ h => e.injective (Subtype.ext h)
  let out (b : B) := Subtype.val '' b.val
  let P : Y → Set Y := Function.extend c out (fun _ => ∅)
  have he (b) : P (c b) = out b := hin.extend_apply _ _ _
  refine ⟨P,fun y => ?_,fun S hs => ?_⟩
  · by_cases hy : ∃ b, c b = y
    · obtain ⟨b,rfl⟩ := hy
      rw [he]
      exact mk_image_le.trans (hb' _ b.property)
    · simp [P,hy]
  · obtain ⟨F,hF,hl,hcov⟩ := hc (Subtype.val ⁻¹' S)
      ((mk_preimage_of_injective _ _ Subtype.val_injective).trans hs)
    let p (b : F) := c ⟨b.val,hF b.property⟩
    refine ⟨range p,mk_range_le.trans_lt hl,fun x hx hv => ?_⟩
    obtain ⟨b,hb,hx'⟩ := mem_sUnion.mp (hcov (show (⟨x,hv⟩ : V).val ∈ S from hx))
    let z : B := ⟨b,hF hb⟩
    refine ⟨c z,mem_range_self (⟨b,hb⟩ : F),(e z).property,?_⟩
    rw [he]
    exact ⟨⟨x,hv⟩,hx',rfl⟩

theorem cover_codes {V : Set Y} (h : CoverBound V κ κ σ #V) :
    ∃ P : Y → Set Y, (∀ y, #(P y) ≤ κ) ∧
      ∀ S : Set Y, #S ≤ κ → ∃ F : Set Y, #F ≤ σ ∧
        ∀ x ∈ S, x ∈ V → ∃ y ∈ F, y ∈ V ∧ x ∈ P y := by
  obtain ⟨P,hP,hc⟩ := cover_codes_strict h
  refine ⟨P,hP,fun S hS => ?_⟩
  obtain ⟨F,hF,he⟩ := hc S hS
  exact ⟨F,hF.le,he⟩

def ExactBound (X : Type u) (κ σ M : Cardinal.{u}) :=
  ∃ P : Set (Set X), #P ≤ M ∧ (∀ C ∈ P, #C ≤ κ) ∧
    ∀ S : Set X, #S ≤ κ → ∃ F : Set (Set X), F ⊆ P ∧ #F < σ ∧ ⋃₀ F = S

/-- The cost of each block may vary. This also handles strictly
sub-limit block sizes with no uniform common bound below the limit. -/
theorem exactBound_of_power {M : Cardinal.{u}} {P : Set (Set X)} (hl : ℵ₀ ≤ M) (hp : #P ≤ M)
    (hb : ∀ C ∈ P, 2 ^ #C ≤ M)
    (hcov : ∀ S : Set X, #S ≤ κ → ∃ F : Set (Set X), F ⊆ P ∧ #F < σ ∧ S ⊆ ⋃₀ F) :
    ExactBound X κ σ M := by
  let B (s : P) := {C : Set X | C ⊆ s.val ∧ #C ≤ κ}
  refine ⟨⋃ s, B s,union_size hl hp (fun s => ?_),?_,?_⟩
  · apply (mk_le_mk_of_subset (show B s ⊆ 𝒫 s.val from fun _ h => h.1)).trans
    rw [mk_powerset]
    exact hb _ s.property
  · intro C hC
    obtain ⟨s,hs⟩ := mem_iUnion.mp hC
    exact hs.2
  · intro S hs
    obtain ⟨F,hf,hl',he⟩ := hcov S hs
    refine ⟨(fun b => b ∩ S) '' F,?_,mk_image_le.trans_lt hl',Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨b,hb,rfl⟩
      exact mem_iUnion.mpr ⟨⟨b,hf hb⟩,inter_subset_left,
        (mk_le_mk_of_subset inter_subset_right).trans hs⟩
    · intro x hx
      obtain ⟨_,⟨b,_,rfl⟩,h⟩ := mem_sUnion.mp hx
      exact h.2
    · intro x hx
      obtain ⟨b,hb,h⟩ := mem_sUnion.mp (he hx)
      exact mem_sUnion.mpr ⟨_,mem_image_of_mem _ hb,h,hx⟩

/-- A direct bound on the number of subsets of each block is sufficient. -/
theorem CoverBound.trim_of_power {β : Cardinal.{u}} (h : CoverBound X β κ σ #X)
    (hl : ℵ₀ ≤ #X) (hb : 2 ^ β ≤ #X) :
    ExactBound X κ σ #X := by
  obtain ⟨P,hp,hc,hcov⟩ := h
  exact exactBound_of_power hl hp (fun C hC =>
    (power_le_power_left (by simp) (hc C hC)).trans hb) hcov

theorem CoverBound.trim {β : Cardinal.{u}} (h : CoverBound X β κ σ #X)
    (hm : μ.IsStrongLimit) (hl : μ ≤ #X) (hb : β < μ) :
    ExactBound X κ σ #X := by
  exact h.trim_of_power (hm.aleph0_le.trans hl) ((hm.isStrongPrelimit hb).le.trans hl)

end InfinitaryCombinatorics.PCF
