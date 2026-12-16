import InfinitaryCombinatorics.MAD.SSHurewicz
import InfinitaryCombinatorics.Filters.Borel

/-!
# Open covers of the Cantor space codes of a MAD ideal

The cover argument of Chodounský–Repovš–Zdomskyy, arXiv:1401.2283,
in the dual ideal convention. We work with arbitrary ambient open
covers of the actual subspace. The two tests use respectively the whole
sequence and every infinite subsequence of a single finite selection.
-/

namespace InfinitaryCombinatorics.SetIdeal
open Set

namespace CodeCovers

/-- Positive coordinates of a point of Cantor space. -/
def supp (x : ℕ → Bool) := {i | x i = true}

/-- The open coordinate term used outside the ideal. -/
def bit (i : ℕ) := {x : ℕ → Bool | x i = true}

/-- The neighbourhood testing disjointness from an entire block. -/
def avoid (t : Set ℕ) := {x : ℕ → Bool | Disjoint t (supp x)}

theorem realize (b : Set ℕ) : ∃ x, supp x = b := by
  classical
  exact ⟨fun i => decide (i ∈ b),by ext; simp [supp]⟩

theorem bit_injective : Function.Injective bit := by
  intro i j e
  obtain ⟨x,hx⟩ := realize {i}
  have hi : x ∈ bit i := show i ∈ supp x from hx.symm ▸ mem_singleton i
  have hj : j ∈ supp x := show x ∈ bit j from e ▸ hi
  rw [hx] at hj
  exact (mem_singleton_iff.mp hj).symm

theorem open_bit (i : ℕ) : IsOpen (bit i) := by
  have hc : Continuous (fun y : ℕ → Bool => y i) := continuous_apply i
  exact (isOpen_discrete ({true} : Set Bool)).preimage hc

theorem open_avoid {t : Set ℕ} (h : t.Finite) : IsOpen (avoid t) := by
  have e : avoid t = ⋂ i ∈ t, (bit i)ᶜ := by
    ext x
    simp only [avoid,mem_setOf,disjoint_left,mem_iInter,mem_compl_iff]
    rfl
  rw [e]
  rw [← h.coe_toFinset]
  apply isOpen_biInter_finset
  intro i _
  have hc : Continuous (fun y : ℕ → Bool => y i) := continuous_apply i
  exact ((isClosed_discrete ({true} : Set Bool)).preimage hc).isOpen_compl

variable {J : SetIdeal ℕ} {U : Set (Set (ℕ → Bool))}

def Pack (U : Set (Set (ℕ → Bool))) (s : Set ℕ) :=
  s.Finite ∧ s.Nonempty ∧ ∃ V : Set (Set (ℕ → Bool)), V.Finite ∧ V ⊆ U ∧ avoid s ⊆ ⋃₀ V

/-- Compactness is applied to the whole Cantor space. For a small b,
add the open coordinate terms for points outside b to the given cover.
The finitely many extra terms chosen form the required block. -/
theorem pack_positive (proper : ¬ J.Small (· ∈ (univ : Set ℕ))) (ho : ∀ V ∈ U, IsOpen V)
    (cover : J.codes ⊆ ⋃₀ U) : FinPositive J {s | Pack U s} := by
  refine ⟨fun s hs => ⟨hs.1,hs.2.1⟩,fun b hb => ?_⟩
  let W := U ∪ bit '' bᶜ
  have op (i : W) : IsOpen i.val := by
    rcases i.property with h | ⟨j,_,e⟩
    · exact ho _ h
    rw [← e]
    exact open_bit j
  have all : (univ : Set (ℕ → Bool)) ⊆ ⋃ i : W, i.val := by
    intro x _
    by_cases h : supp x ⊆ b
    · obtain ⟨V,hV,hx⟩ := cover (show x ∈ J.codes from J.subset_small hb (fun _ hi => h hi))
      exact mem_iUnion.mpr ⟨⟨V,Or.inl hV⟩,hx⟩
    obtain ⟨i,hi,nb⟩ := not_subset.mp h
    exact mem_iUnion.mpr ⟨⟨bit i,Or.inr ⟨i,nb,rfl⟩⟩,hi⟩
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover _ op all
  let V : Set (Set (ℕ → Bool)) := Subtype.val '' (F : Set W)
  have fv : V.Finite := F.finite_toSet.image _
  obtain ⟨k,_,out⟩ := not_subset.mp (show ¬ univ ⊆ b from fun h =>
    proper (J.subset_small hb (fun i hi => h hi)))
  let s := insert k ((bit ⁻¹' V) ∩ bᶜ)
  have fs : s.Finite := ((fv.preimage bit_injective.injOn).inter_of_left _).insert _
  refine ⟨s,⟨fs,insert_nonempty _ _,V ∩ U,fv.inter_of_left _,inter_subset_right,?_⟩,?_⟩
  · intro x hx
    obtain ⟨i,hi,hm⟩ := mem_iUnion₂.mp (hF (mem_univ x))
    have mem : i.val ∈ V := ⟨i,hi,rfl⟩
    rcases i.property with h | ⟨j,nj,e⟩
    · exact ⟨i.val,⟨mem,h⟩,hm⟩
    rw [← e] at mem hm
    exact (disjoint_left.mp hx (mem_insert_of_mem _ (show j ∈ (bit ⁻¹' V) ∩ bᶜ from
      ⟨mem,nj⟩)) hm).elim
  apply disjoint_left.mpr
  rintro i (rfl | h) hi
  · exact out hi
  · exact h.2 hi


theorem avoid_injective : Function.Injective avoid := by
  intro s t e
  ext i
  obtain ⟨x,hx⟩ := realize {i}
  have test : x ∈ avoid s ↔ x ∈ avoid t := by rw [e]
  simpa only [avoid,mem_setOf,hx,disjoint_singleton_right,not_iff_not] using test

end CodeCovers

open CodeCovers

/-- Choose finite pieces once, then require a cover on every specified
index set. Open sets are ambient opens, only members of J.codes must be
covered. No countability condition on any one cover. -/
def SelectCodes (J : SetIdeal ℕ) (T : Set (Set ℕ)) : Prop :=
  ∀ U : ℕ → Set (Set (ℕ → Bool)), (∀ n, (∀ W ∈ U n, IsOpen W) ∧ J.codes ⊆ ⋃₀ (U n)) →
    ∃ V : ℕ → Set (Set (ℕ → Bool)), (∀ n, (V n).Finite ∧ V n ⊆ U n) ∧
      ∀ D ∈ T, J.codes ⊆ ⋃ n ∈ D, ⋃₀ (V n)

def HurewiczCodes (J : SetIdeal ℕ) : Prop := SelectCodes J {D | D.Infinite}

def MengerCodes (J : SetIdeal ℕ) : Prop := SelectCodes J {univ}

variable {J : SetIdeal ℕ}

theorem selectCodes_iff (proper : ¬ J.Small (· ∈ (univ : Set ℕ))) (T : Set (Set ℕ)) :
    J.SelectCodes T ↔ ∀ X : ℕ → Set (Set ℕ), (∀ n, J.FinPositive (X n)) →
      ∃ Y : ℕ → Set (Set ℕ), (∀ n, (Y n).Finite ∧ Y n ⊆ X n) ∧
        ∀ D ∈ T, J.FinPositive (⋃ n ∈ D, Y n) := by
  constructor
  · intro h X hx
    let U (n : ℕ) := avoid '' X n
    have good (n) : (∀ W ∈ U n, IsOpen W) ∧ J.codes ⊆ ⋃₀ (U n) := by
      constructor
      · rintro _ ⟨s,hs,rfl⟩
        exact open_avoid ((hx n).1 s hs).1
      intro x hm
      obtain ⟨s,hs,hd⟩ := (hx n).2 (supp x) hm
      exact ⟨avoid s,mem_image_of_mem _ hs,hd⟩
    obtain ⟨V,hv,hd⟩ := h U good
    let Y (n) := {s ∈ X n | avoid s ∈ V n}
    have pick (n) : (Y n).Finite ∧ Y n ⊆ X n :=
      ⟨((hv n).1.preimage avoid_injective.injOn).subset (fun _ hs => hs.2),sep_subset _ _⟩
    refine ⟨Y,pick,fun D hD => ⟨?_,?_⟩⟩
    · intro s hm
      obtain ⟨n,_,hn⟩ := mem_iUnion₂.mp hm
      exact (hx n).1 _ hn.1
    intro b hb
    obtain ⟨x,hx⟩ := realize b
    have mem : x ∈ J.codes := show J.Small (· ∈ supp x) from hx.symm ▸ hb
    obtain ⟨n,hn,W,hw,hxW⟩ := mem_iUnion₂.mp (hd D hD mem)
    obtain ⟨s,hs,rfl⟩ := (hv n).2 hw
    exact ⟨s,mem_iUnion₂.mpr ⟨n,hn,hs,hw⟩,hx ▸ (show Disjoint s (supp x) from hxW)⟩
  intro h U hu
  obtain ⟨Y,hy,hd⟩ := h (fun n => {s | Pack (U n) s})
    (fun n => pack_positive proper (hu n).1 (hu n).2)
  choose V fv sub cov using fun n (s : Y n) => ((hy n).2 s.property).2.2
  have fin (n) : (⋃ s : Y n, V n s).Finite := by
    letI := (hy n).1.to_subtype
    exact finite_iUnion (fv n)
  refine ⟨fun n => ⋃ s : Y n, V n s,fun n => ⟨fin n,iUnion_subset (sub n)⟩,?_⟩
  intro D hD x hm
  obtain ⟨s,hs,hx⟩ := (hd D hD).2 (supp x) hm
  obtain ⟨n,hn,hs⟩ := mem_iUnion₂.mp hs
  obtain ⟨W,hw,hx⟩ := cov n ⟨s,hs⟩ hx
  exact mem_iUnion₂.mpr ⟨n,hn,W,mem_iUnion.mpr ⟨⟨s,hs⟩,hw⟩,hx⟩

theorem hurewiczCodes_iff (proper : ¬ J.Small (· ∈ (univ : Set ℕ))) :
    J.HurewiczCodes ↔ J.FinHurewicz :=
  selectCodes_iff proper _

theorem mengerCodes_iff (proper : ¬ J.Small (· ∈ (univ : Set ℕ))) :
    J.MengerCodes ↔ J.FinCanjar := by
  unfold MengerCodes
  rw [selectCodes_iff proper]
  simp [FinCanjar]

theorem hurewiczCodes_iff_eventually :
    J.HurewiczCodes ↔
      ∀ U : ℕ → Set (Set (ℕ → Bool)), (∀ n, (∀ W ∈ U n, IsOpen W) ∧ J.codes ⊆ ⋃₀ (U n)) →
        ∃ V : ℕ → Set (Set (ℕ → Bool)), (∀ n, (V n).Finite ∧ V n ⊆ U n) ∧
          ∀ x ∈ J.codes, ∃ k, ∀ n ≥ k, x ∈ ⋃₀ (V n) := by
  constructor
  · intro h U hu
    obtain ⟨V,hv,hd⟩ := h U hu
    refine ⟨V,hv,fun x hx => ?_⟩
    let D := {n | x ∉ ⋃₀ (V n)}
    have fin : D.Finite := by
      by_contra inf
      obtain ⟨n,hn,mem⟩ := mem_iUnion₂.mp (hd D inf hx)
      exact hn mem
    obtain ⟨k,hk⟩ := fin.bddAbove
    exact ⟨k+1,fun n hn => Classical.byContradiction fun m =>
      Nat.not_succ_le_self _ (hn.trans (hk (show n ∈ D from m)))⟩
  intro h U hu
  obtain ⟨V,hv,late⟩ := h U hu
  refine ⟨V,hv,fun D hD x hx => ?_⟩
  obtain ⟨k,hk⟩ := late x hx
  obtain ⟨n,hn,hnk⟩ := (show D.Infinite from hD).exists_gt k
  exact mem_iUnion₂.mpr ⟨n,hn,hk n hnk.le⟩

end InfinitaryCombinatorics.SetIdeal

namespace InfinitaryCombinatorics
open Set SetIdeal

theorem SS.hurewiczCodes {A : Set (Set ℕ)} (h : SS A) (ha : R0.AlmostDisjoint A) :
    HurewiczCodes (generatedIdeal A) :=
  (hurewiczCodes_iff (J := generatedIdeal A) (ideal_proper_of_infinite_ad ha)).mpr
    (h.finHurewicz ha.2)

end InfinitaryCombinatorics
