import InfinitaryCombinatorics.PCF.ClubInterleave
import InfinitaryCombinatorics.PCF.ClubFactorLimit
import InfinitaryCombinatorics.PCF.Localization
import InfinitaryCombinatorics.PCF.SingularArithmetic

/-!
# Localizing countable spectra away from large pseudopowers

The exceptional set is tested for stationarity in the initial ordinal of
a singular cardinal L of cofinality ℵ₁. Only countable-cofinality singular
cardinals below L whose ordinary pseudopower is strictly above L matter.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set

universe u
variable {u₀ L : Cardinal.{u}}

/-- A point of L codes a singular cardinal of cofinality ω with pp above L. -/
def highCountablePp (L : Cardinal.{u}) : Set (Point L) :=
  {x | ∃ μ < L, (Ordinal.ToType.mk.symm x).val = μ.ord ∧ μ.IsSingular ∧
    μ.ord.cof = ℵ₀ ∧ L < pseudopower μ}

/-- Local nonstationarity up to an inclusive bound. -/
def QuietThrough (u₀ : Cardinal.{u}) : Prop :=
  ∀ L ≤ u₀, L.IsSingular → L.ord.cof = ℵ₁ → ¬ IsStationary (highCountablePp L)

/-- The countable-cofinality fragment of SSH suffices in this interval. -/
theorem quietThrough_of_pp
    (h : ∀ μ < u₀, μ.IsSingular → μ.ord.cof = ℵ₀ → pseudopower μ = Order.succ μ) :
    QuietThrough u₀ := by
  intro L bound _ _ sta
  obtain ⟨_,μ,lt,_,hs,hcf,high⟩ := sta.nonempty
  rw [h μ (lt.trans_le bound) hs hcf] at high
  exact high.not_ge (Order.succ_le_of_lt lt)

theorem ShelahStrong.quietThrough (h : ShelahStrong.{u}) (u₀ : Cardinal.{u}) :
    QuietThrough u₀ := quietThrough_of_pp (fun μ _ hs _ => h μ hs)

/-- Countably many high points cannot be stationary at cofinality ℵ₁. -/
theorem quietThrough_of_countable
    (h : ∀ L ≤ u₀, L.IsSingular → L.ord.cof = ℵ₁ → (highCountablePp L).Countable) :
    QuietThrough u₀ := by
  intro L bound hs hcf sta
  have small := (Order.cof_le sta.isCofinal).trans
    (le_aleph0_iff_set_countable.mpr (h L bound hs hcf))
  simp only [Point, Ordinal.cof_toType, hcf] at small
  exact aleph0_lt_aleph_one.not_ge small

/-- A non-coordinate in a countable progressive spectrum has an ordinary
pseudopower bound at a strict factor limit of cofinality ω. -/
theorem Possible.countable_coordinate_or_pp {I : Type u} {a : I → Cardinal.{u}}
    {τ : Cardinal.{u}} (h : Possible a τ) (size : #I ≤ ℵ₀)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) :
    τ ∈ range a ∨ ∃ μ, FactorLimit a μ ∧ μ.IsSingular ∧ μ.ord.cof = ℵ₀ ∧
      τ ≤ pseudopower μ := by
  rcases ((completePossible_aleph0_iff hr).mpr h).coordinate_or_limit hr hp with
    coord | ⟨μ,hl,rep⟩
  · exact Or.inl coord
  have hs := hl.singular hr hp
  have inf := (isRegular_cof (isSuccLimit_ord hs.aleph0_le)).aleph0_le
  have eq : μ.ord.cof = ℵ₀ := le_antisymm (hl.cof_le.trans size) inf
  have eq' : μ.ord.cof = #I := le_antisymm hl.cof_le (size.trans inf)
  refine Or.inr ⟨μ,hl,hs,eq,?_⟩
  rw [← ppGammaStrict_cof hs, eq']
  exact rep.le_pp

/-- Thin a cofinal row to a cofinal row on which *every* countable
subproduct has all its possible cofinalities at most L. -/
theorem thin_of_not_isStationary (h : ¬ IsStationary (highCountablePp L))
    (hcf : L.ord.cof = ℵ₁) {b : Point (ℵ₁ : Cardinal.{u}) → Cardinal.{u}}
    (hr : ∀ i, (b i).IsRegular) (large : ∀ i, ℵ₀ < b i) (hb : ∀ i, b i < L)
    (cof : ∀ ξ < L, ∃ i, ξ < b i) :
    ∃ e : Point (ℵ₁ : Cardinal.{u}) → Point (ℵ₁ : Cardinal.{u}),
      StrictMono (b ∘ e) ∧ (∀ ξ < L, ∃ i, ξ < b (e i)) ∧
      ∀ τ, SmallOn (b ∘ e) ℵ₀ univ τ → τ ≤ L := by
  obtain ⟨D,club,disj⟩ := not_isStationary_iff.mp h
  obtain ⟨e,hg,cof',m,sep⟩ := interleave_club isRegular_aleph_one hcf hb cof club
  refine ⟨e,hg,cof',?_⟩
  rintro τ ⟨T,_,size,hw⟩
  have hx := (possible_restrict_iff (a := b ∘ e) (fun i => hr (e i)) T).mpr hw
  rcases hx.countable_coordinate_or_pp size (fun i => hr (e i.val))
      (fun i => size.trans_lt (large (e i.val))) with ⟨i,rfl⟩ | ⟨μ,lim,sing,cf,le⟩
  · exact (hb (e i.val)).le
  have low := factorLimit_lt_of_countable (r := b ∘ e) lim size hcf (fun i => hb (e i))
  obtain ⟨x,hxD,val⟩ := factorLimit_mem_club club hg sep lim low
  apply le_of_not_gt
  intro high
  have hx : x ∈ highCountablePp L := ⟨μ,low,val,sing,cf,high.trans_le le⟩
  exact disjoint_left.mp disj hx hxD

/-- Apply the local nonstationarity assumption at this particular L. -/
theorem QuietThrough.thin (h : QuietThrough u₀) (hl : L ≤ u₀) (hs : L.IsSingular)
    (hcf : L.ord.cof = ℵ₁) {b : Point (ℵ₁ : Cardinal.{u}) → Cardinal.{u}}
    (hr : ∀ i, (b i).IsRegular) (large : ∀ i, ℵ₀ < b i) (hb : ∀ i, b i < L)
    (cof : ∀ ξ < L, ∃ i, ξ < b i) :
    ∃ e : Point (ℵ₁ : Cardinal.{u}) → Point (ℵ₁ : Cardinal.{u}),
      StrictMono (b ∘ e) ∧ (∀ ξ < L, ∃ i, ξ < b (e i)) ∧
      ∀ τ, SmallOn (b ∘ e) ℵ₀ univ τ → τ ≤ L :=
  thin_of_not_isStationary (h L hl hs hcf) hcf hr large hb cof

end InfinitaryCombinatorics.PCF
