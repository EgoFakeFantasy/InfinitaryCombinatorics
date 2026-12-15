import InfinitaryCombinatorics.Forcing.MadMathiasCanjar

/-!
# Identifying the dual filters in the two Mathias criteria

Specialize the MAD order to all small sets of an ideal containing Fin.
For a free filter the reservoirs are then *exactly* the filter elements,
and the bit complement identifies the actual Cantor subspaces in the
cover statements. This recovers the filter formulations of Theorems
1.1 and 1.4 of Chodounský–Repovš–Zdomskyy, arXiv:1401.2283.
-/

namespace InfinitaryCombinatorics.Forcing.MadMathias
open Set SetIdeal

def smallFamily (J : SetIdeal ℕ) : Set (Set ℕ) := {a | J.Small (· ∈ a)}

theorem generated_small {J : SetIdeal ℕ}
    (fin : ∀ a : Set ℕ, a.Finite → J.Small (· ∈ a)) :
    generatedIdeal (smallFamily J) = J := by
  classical
  apply PcfProject.Ideal.ext
  intro s
  change InIdeal (smallFamily J) {i | s i} ↔ J.Small (· ∈ s)
  refine ⟨?_,fun h => inIdeal_of_mem h⟩
  rintro ⟨F,hf,sub,he⟩
  have hs : J.Small (· ∈ (⋃ a ∈ F, a : Set ℕ)) := by
    have hh := (J.finset_small_iff hf.toFinset (fun a i => i ∈ a)).mpr
      (fun a ha => sub (hf.mem_toFinset.mp ha))
    exact J.subset_small hh fun i hi => by
      obtain ⟨a,ha,ia⟩ := mem_iUnion₂.mp hi
      exact ⟨a,hf.mem_toFinset.mpr ha,ia⟩
  apply J.subset_small (J.union_small hs (fin _ he))
  intro i hi
  by_cases mem : i ∈ ⋃ a ∈ F, a
  · exact Or.inl mem
  exact Or.inr ⟨hi,mem⟩

variable {F : Filter ℕ}

def generators (F : Filter ℕ) := smallFamily (ofFilter F)

theorem generated_filter (free : F ≤ Filter.cofinite) :
    generatedIdeal (generators F) = ofFilter F := by
  apply generated_small
  intro a ha
  change aᶜ ∈ F
  exact free ha.compl_mem_cofinite

theorem reservoir_iff (free : F ≤ Filter.cofinite) (s : Set ℕ) :
    InIdeal (generators F) (univ \ s) ↔ s ∈ F := by
  change (generatedIdeal (generators F)).Small (· ∈ (univ \ s : Set ℕ)) ↔ _
  rw [generated_filter free]
  change ((univ \ s)ᶜ : Set ℕ) ∈ F ↔ _
  rw [show (univ \ s)ᶜ = s from by ext i; simp]

theorem proper_filter [F.NeBot] (free : F ≤ Filter.cofinite) :
    ¬ InIdeal (generators F) univ := by
  simpa using (mt (reservoir_iff free ∅).mp (Filter.empty_notMem F))

/-- Codes whose *positive*, not negative, coordinates belong to F. -/
def filterCodes (F : Filter ℕ) : Set (ℕ → Bool) :=
  {x | {n | x n = true} ∈ F}

def flip (x : ℕ → Bool) (n : ℕ) := !(x n)

theorem flip_flip : Function.Involutive flip := by
  intro x
  ext n
  simp [flip]

theorem continuous_flip : Continuous flip := by
  refine continuous_pi fun n => ?_
  exact (show Continuous (fun b : Bool => !b) from continuous_of_discreteTopology).comp
    (continuous_apply n)

theorem mem_flip (x : ℕ → Bool) :
    flip x ∈ filterCodes F ↔ x ∈ (ofFilter F).codes := by
  change {n | (!(x n)) = true} ∈ F ↔ {n | ¬ x n = true} ∈ F
  simp

/-- The cover property of the actual (positive-coordinate) subspace. -/
def Covers (S : Set (ℕ → Bool)) (T : Set (Set ℕ)) : Prop :=
  ∀ U : ℕ → Set (Set (ℕ → Bool)), (∀ n, (∀ W ∈ U n, IsOpen W) ∧ S ⊆ ⋃₀ (U n)) →
    ∃ V : ℕ → Set (Set (ℕ → Bool)), (∀ n, (V n).Finite ∧ V n ⊆ U n) ∧
      ∀ D ∈ T, S ⊆ ⋃ n ∈ D, ⋃₀ (V n)

theorem covers_flip {S R : Set (ℕ → Bool)} {T : Set (Set ℕ)}
    (eq : ∀ x, flip x ∈ S ↔ x ∈ R) (hs : Covers S T) : Covers R T := by
  let pull (U : Set (ℕ → Bool)) := flip ⁻¹' U
  have pp (U : Set (ℕ → Bool)) : pull (pull U) = U := by
    ext x
    change flip (flip x) ∈ U ↔ x ∈ U
    rw [flip_flip x]
  intro U hu
  have pullCover (n : ℕ) : (∀ W ∈ pull '' U n, IsOpen W) ∧ S ⊆ ⋃₀ (pull '' U n) := by
    constructor
    · rintro _ ⟨W,hW,rfl⟩
      exact (hu n).1 W hW |>.preimage continuous_flip
    intro x hx
    have mem : flip x ∈ R := (eq (flip x)).mp (by rwa [flip_flip x])
    obtain ⟨W,hw,hit⟩ := (hu n).2 mem
    exact ⟨pull W,mem_image_of_mem _ hw,hit⟩
  obtain ⟨V,hv,hit⟩ := hs _ pullCover
  refine ⟨fun n => pull '' V n,fun n => ⟨(hv n).1.image _,?_⟩,?_⟩
  · rintro _ ⟨W,hW,rfl⟩
    obtain ⟨Y,hy,rfl⟩ := (hv n).2 hW
    rwa [pp]
  intro D hd x hx
  obtain ⟨n,hn,W,hw,mem⟩ := mem_iUnion₂.mp (hit D hd ((eq x).mpr hx))
  exact mem_iUnion₂.mpr ⟨n,hn,pull W,mem_image_of_mem _ hw,mem⟩

theorem filter_covers_iff (free : F ≤ Filter.cofinite) (T : Set (Set ℕ)) :
    Covers (filterCodes F) T ↔ SelectCodes (generatedIdeal (generators F)) T := by
  rw [generated_filter free]
  refine ⟨fun h => covers_flip mem_flip h,fun h => covers_flip (S := (ofFilter F).codes) ?_ h⟩
  intro x
  rw [← mem_flip,flip_flip x]

/-- Theorem 1.1, with F itself as the Menger subspace. -/
theorem canjar_filter_iff [F.NeBot] (free : F ≤ Filter.cofinite) :
    NoDominating (generators F) ↔ Covers (filterCodes F) {univ} :=
  (no_dominating_iff (proper_filter free)).trans (filter_covers_iff free _).symm

/-- Theorem 1.4, with F itself as the Hurewicz subspace. -/
theorem almost_bounding_filter_iff [F.NeBot] (free : F ≤ Filter.cofinite) :
    AlmostBounding (generators F) ↔ Covers (filterCodes F) {D | D.Infinite} :=
  (almost_bounding_iff (proper_filter free)).trans (filter_covers_iff free _).symm

theorem preserves_filter_iff [F.NeBot] (free : F ≤ Filter.cofinite) :
    PreservesUnbounded (generators F) ↔ Covers (filterCodes F) {D | D.Infinite} :=
  (preserves_iff (proper_filter free)).trans (filter_covers_iff free _).symm

end InfinitaryCombinatorics.Forcing.MadMathias
