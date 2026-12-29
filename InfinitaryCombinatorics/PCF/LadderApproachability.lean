import InfinitaryCombinatorics.PCF.WeakApproachability
import InfinitaryCombinatorics.Principles.ShelahGuessing.Ladders

/-!
# Earlier approximations on a fixed almost disjoint ladder support

Given the ladders, a countable test meets only continuum many of them
infinitely often. For a fixed early table the meeting family contributes
at most χ tests. A club closes the set of hit points below each later
point, so that the conclusion holds on the original ladder support.
-/

namespace InfinitaryCombinatorics.PCF
open Set Cardinal Ordinal
open ShelahGuessing (Level CofinalIn)
universe u
variable {χ : Cardinal.{u}} {S : Set (Level χ)} {A : Level χ → Set (Level χ)}

/-- This also rules out early covers that do not keep the chosen table
inside the initial segment. Neither stationarity nor cofinality of the
family members is required for this local avoidance statement. -/
theorem ad_avoids_weak_tables (big : ℵ₁ ≤ χ) (meet : ShelahGuessing.H ℵ₁ χ)
    (small : 2 ^ (ℵ₀ : Cardinal.{u}) < Order.succ χ)
    (ad : ∀ γ ∈ S, ∀ δ ∈ S, γ ≠ δ → (A γ ∩ A δ).Finite)
    (D : Level χ → Set (Level χ)) (count : ∀ i, #(D i) ≤ ℵ₀) :
    ∃ C : Set (Level χ), IsClub C ∧
      ∀ γ ∈ C, γ ∈ S → ℵ₀ ≤ Order.cof (Iio γ) → A γ ⊆ Iio γ → ℵ₁ ≤ #(A γ) →
        ¬ ∃ U, CofinalIn U γ ∧ ∀ B ⊆ U, #B = ℵ₀ → ∃ i < γ, B ⊆ D i := by
  have inf := aleph0_lt_aleph_one.le.trans big
  have hu := inf.trans_lt (Order.lt_succ χ)
  have reg := isRegular_succ inf
  obtain ⟨H,num,len,hit⟩ := meet.hit_functions inf
  let g (b : Level χ) : Iio b ↪ Point χ :=
    Classical.choice ((ShelahGuessing.level_size b).trans_eq (mk_ord_toType _).symm)
  let T (i : Level χ) (t : H) :=
    ⋃ b : D i, ShelahGuessing.pull (Iio b.val) (g b.val) t.val
  have size (i) (t : H) : #(T i t) ≤ ℵ₀ :=
    union_size le_rfl (count i) fun b =>
      (ShelahGuessing.pull_size _ (g b.val).injective _).trans (len _ t.property)
  let bad (i : Level χ) (t : H) := {γ ∈ S | #(T i t ∩ A γ : Set (Level χ)) = ℵ₀}
  have few (i) (t : H) : #(bad i t) < Order.succ χ := by
    by_cases eq : #(T i t) = ℵ₀
    · exact (ShelahGuessing.hit_support_bound ad _ eq).trans_lt small
    have empty : bad i t = ∅ := eq_empty_iff_forall_notMem.mpr fun γ h =>
      eq (le_antisymm (size i t) (h.2.ge.trans (mk_le_mk_of_subset inter_subset_left)))
    rw [empty]
    exact (mk_lt_aleph0 _).trans hu
  obtain ⟨C,club,early⟩ := ShelahGuessing.closure_club reg hu (fun i => ⋃ t : H, bad i t)
    (fun i => (card_iUnion_lt_iff_forall_of_isRegular reg (num.trans_lt (Order.lt_succ _))).mpr
      (few i))
  refine ⟨C,club,?_⟩
  rintro γ hγ member cf sub large ⟨U,cof,read⟩
  choose b mem above _ using fun x : A γ => cof.2.2 _ (sub x.property)
  let code (x : A γ) := g (b x) ⟨x.val,above x⟩
  obtain ⟨t,ht,many⟩ := hit (A γ) code large
  obtain ⟨V,inside,nV⟩ := le_mk_iff_exists_subset.mp many
  obtain ⟨B,inU,nB,inc⟩ := ShelahGuessing.extend_countable
    (show b '' V ⊆ U from image_subset_iff.mpr fun x _ => mem x)
    (mk_image_le.trans_eq nV) (cf.trans cof.cof_le)
  obtain ⟨i,hi,inD⟩ := read _ inU nB
  let j : H := ⟨t,ht⟩
  have keep : Subtype.val '' V ⊆ T i j ∩ A γ := by
    rintro _ ⟨x,hx,rfl⟩
    have used := inD (inc (mem_image_of_mem b hx))
    exact ⟨mem_iUnion.mpr ⟨⟨b x,used⟩,⟨x.val,above x⟩,inside hx,rfl⟩,x.property⟩
  have badHere : γ ∈ bad i j := ⟨member,
    le_antisymm ((mk_le_mk_of_subset inter_subset_left).trans (size i j))
      ((nV.ge.trans_eq (mk_image_eq Subtype.val_injective).symm).trans
        (mk_le_mk_of_subset keep))⟩
  exact (lt_irrefl γ) (early γ hγ i hi (mem_iUnion.mpr ⟨j,badHere⟩))

variable (shape : ∀ γ ∈ S, Order.cof (Iio γ) = ℵ₁ ∧ CofinalIn (A γ) γ ∧
    typeLT (A γ) = (ℵ₁ : Cardinal.{u}).ord)
  (ad : ∀ γ ∈ S, ∀ δ ∈ S, γ ≠ δ → (A γ ∩ A δ).Finite)
include shape ad

/-- On every subset of the fixed ladder support the approachability
ideal agrees with the nonstationary ideal. -/
theorem approachabilitySmall_iff_ns_on_ladders (big : ℵ₁ ≤ χ)
    (meet : ShelahGuessing.H ℵ₁ χ) (small : 2 ^ (ℵ₀ : Cardinal.{u}) < Order.succ χ)
    {T : Set (Level χ)} (sub : T ⊆ S) :
    ApproachabilitySmall T ↔ PcfProject.Nonstationary T := by
  refine ⟨?_,approachabilitySmall_of_ns T⟩
  rintro ⟨P,_,B,hB,app⟩
  have inf := aleph0_lt_aleph_one.le.trans big
  obtain ⟨D,card,read⟩ := weak_tables_of_approachable inf P
  obtain ⟨C,hC,avoid⟩ := ad_avoids_weak_tables big meet small ad D (fun i => (card i).le)
  refine ⟨_,hB.inter (ShelahGuessing.level_cof inf) hC,?_⟩
  rintro γ ⟨hγ,hγ'⟩ mem
  obtain ⟨cf,cof,ord⟩ := shape γ (sub mem)
  obtain ⟨U,hU,cover⟩ := read γ cf (app γ hγ mem)
  apply avoid γ hγ' (sub mem) (aleph0_lt_aleph_one.le.trans_eq cf.symm) cof.1
    (ShelahGuessing.size_of_type ord).ge
  refine ⟨U,hU,?_⟩
  intro Y hy eq
  obtain ⟨i,hi,_,inc⟩ := cover Y hy eq
  exact ⟨i,hi,inc⟩

/-- The points admitting a prescribed approximation form a
nonstationary subset of the given support. -/
theorem nonstationary_early_on_ladders (big : ℵ₁ ≤ χ)
    (localBound : ∀ ρ < χ, ℵ₀ < ρ → countableCof ρ < Order.succ χ)
    (small : 2 ^ (ℵ₀ : Cardinal.{u}) < Order.succ χ)
    {E : Level χ → Level χ → Set (Level χ)} (slices : NarrowSlices E) :
    PcfProject.Nonstationary {γ ∈ S | EarlyApproximation E γ} := by
  have inf := aleph0_lt_aleph_one.trans_le big
  obtain ⟨D,B,card,hB,read⟩ := weak_tables_of_slices inf localBound slices
  obtain ⟨C,hC,avoid⟩ := ad_avoids_weak_tables big (meeting_of_local_countableCof big localBound)
    small ad D (fun i => (card i).le)
  refine ⟨_,hB.inter (ShelahGuessing.level_cof inf.le) hC,?_⟩
  rintro γ ⟨hγ,hγ'⟩ ⟨mem,app⟩
  obtain ⟨cf,cof,ord⟩ := shape γ mem
  have high := aleph0_lt_aleph_one.trans_eq cf.symm
  obtain ⟨U,hU,cover⟩ := read γ hγ high app
  apply avoid γ hγ' mem high.le cof.1 (ShelahGuessing.size_of_type ord).ge
  refine ⟨U,hU,?_⟩
  intro Y hy eq
  obtain ⟨i,hi,_,inc⟩ := cover Y hy eq
  exact ⟨i,hi,inc⟩

end InfinitaryCombinatorics.PCF
