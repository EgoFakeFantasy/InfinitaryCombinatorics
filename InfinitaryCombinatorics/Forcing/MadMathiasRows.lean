import InfinitaryCombinatorics.MAD.SummableRows
import InfinitaryCombinatorics.Forcing.MadMathiasFilter
import InfinitaryCombinatorics.Forcing.OrderProjection

/-!
# Reading finite successive rows in the dual-filter Mathias order

For a successive Rudin–Blass reduction to a restriction one can project
the concrete orders directly. Unused coordinates need not be discarded
from the source reservoir. When a fibre meets the stem and the remaining
reservoir, its label is removed from the target reservoir.
-/

namespace InfinitaryCombinatorics.Forcing.MadMathias
open Set SetIdeal

variable {A B : Set (Set ℕ)} (d : SuccessiveRB (generatedIdeal A) (generatedIdeal B))

def labels (X : Set ℕ) := {i | ∃ k ∈ X, k ∈ d.row i}

theorem labels_finite {X : Set ℕ} (h : X.Finite) : (labels d X).Finite := by
  have one (k) : {i | k ∈ d.row i}.Subsingleton := fun _ m _ n => d.unique m n
  exact (h.biUnion (t := fun k => {i | k ∈ d.row i}) (fun k _ => (one k).finite)).subset
    fun _ ⟨k,m,n⟩ => mem_iUnion₂.mpr ⟨k,m,n⟩

theorem labels_small {X : Set ℕ} (h : InIdeal B (univ \ X)) :
    InIdeal A (univ \ labels d X) := by
  apply (d.test (univ \ labels d X)).mpr
  refine h.mono fun k m => ?_
  obtain ⟨i,mi,e⟩ := mem_iUnion₂.mp m
  exact ⟨mem_univ _,fun n => mi.2 ⟨k,n,e⟩⟩

noncomputable def foldRows (p : Poset B univ) : Poset A univ :=
  ⟨(labels_finite d p.stem.finite_toSet).toFinset,labels d p.pool \ labels d p.stem,
    subset_univ _,subset_univ _,
    ((labels_small d p.small).union (inIdeal_of_finite A (labels_finite d p.stem.finite_toSet))).mono
      (fun _ m => or_iff_not_imp_right.mpr fun n => ⟨m.1,fun u => m.2 ⟨u,n⟩⟩),
    by
      intro i mi j hj
      obtain ⟨a,ma,ia⟩ := (labels_finite d p.stem.finite_toSet).mem_toFinset.mp mi
      obtain ⟨b,mb,jb⟩ := hj.1
      rcases lt_trichotomy i j with l | e | l
      · exact l
      · exact (hj.2 ⟨a,ma,e ▸ ia⟩).elim
      exact ((p.later _ ma _ mb).not_ge (d.sep l _ jb _ ia).le).elim⟩

theorem label_stem {p : Poset B univ} {i : ℕ} :
    i ∈ (foldRows d p).stem ↔ i ∈ labels d p.stem :=
  (labels_finite d p.stem.finite_toSet).mem_toFinset

theorem foldRows_mono : Monotone (foldRows d) := by
  intro p q l
  have growing : labels d q.stem ⊆ labels d p.stem := by
    rintro _ ⟨a,ha,m⟩
    exact ⟨a,l.1 ha,m⟩
  refine ⟨fun _ m => (label_stem d (p := p)).mpr (growing ((label_stem d (p := q)).mp m)),?_,?_⟩
  · rintro i ⟨⟨a,ha,m⟩,e⟩
    exact ⟨⟨a,l.2.1 ha,m⟩,fun n => e (growing n)⟩
  intro i m e
  obtain ⟨a,ha,ma⟩ := (label_stem d).mp m
  have no : i ∉ labels d q.stem := mt (label_stem d (p := q)).mpr e
  exact ⟨⟨a,l.2.2 _ ha (fun t => no ⟨a,t,ma⟩),ma⟩,no⟩

theorem foldRows_lift {p : Poset B univ} {q : Poset A univ} (l : q ≤ foldRows d p) :
    ∃ r ≤ p, foldRows d r ≤ q := by
  let x := (p.stem : Set ℕ) ∪ ⋃ i ∈ (q.stem : Set ℕ), d.row i ∩ p.pool
  have fx : x.Finite := p.stem.finite_toSet.union
    (q.stem.finite_toSet.biUnion fun i _ => (d.fin i).subset inter_subset_left)
  let bad := ⋃ i ∈ (univ \ q.pool), d.row i
  have sm : InIdeal B bad := (d.test _).mp q.small
  have fl : InIdeal B (univ \ (p.pool \ bad)) :=
    (p.small.union sm).mono fun a h => or_iff_not_imp_right.mpr fun e =>
      ⟨h.1,fun m => h.2 ⟨m,e⟩⟩
  obtain ⟨r,rs,rp⟩ := normalize (t := fx.toFinset) (subset_univ _) fl
  have rstem (a) : a ∈ r.stem ↔ a ∈ x := by rw [rs]; exact fx.mem_toFinset
  have below : r ≤ p := by
    refine ⟨fun _ m => (rstem _).mpr (Or.inl m),rp.trans diff_subset,?_⟩
    intro a m n
    obtain ⟨_,_,_,h⟩ := mem_iUnion₂.mp (((rstem a).mp m).resolve_left n)
    exact h
  have labels_eq (i) : i ∈ (foldRows d r).stem ↔ i ∈ q.stem := by
    rw [label_stem]
    constructor
    · rintro ⟨a,m,h⟩
      rcases (rstem _).mp m with e | e
      · exact l.1 ((label_stem d (p := p)).mpr ⟨a,e,h⟩)
      obtain ⟨j,n,z,_⟩ := mem_iUnion₂.mp e
      exact (d.unique z h) ▸ (show j ∈ q.stem from n)
    intro m
    by_cases n : i ∈ (foldRows d p).stem
    · exact (label_stem d).mp ((foldRows_mono d below).1 n)
    obtain ⟨⟨a,pa,ha⟩,_⟩ := l.2.2 i m n
    exact ⟨a,(rstem a).mpr (Or.inr (mem_iUnion₂.mpr ⟨i,m,ha,pa⟩)),ha⟩
  refine ⟨r,below,fun _ m => (labels_eq _).mpr m,?_,fun i m n => (n ((labels_eq i).mp m)).elim⟩
  rintro i ⟨⟨a,m,h⟩,_⟩
  exact Classical.byContradiction fun n => (rp m).2 (mem_iUnion₂.mpr ⟨i,⟨mem_univ _,n⟩,h⟩)

theorem foldRows_projection : IsProjection (foldRows d) where
  mono := foldRows_mono d
  dense p := by
    have l : p ≤ foldRows d (first B univ) := by
      have m (i : ℕ) : i ∉ labels d (first B univ).stem := by
        rintro ⟨a,ha,_⟩; exact Finset.notMem_empty _ ha
      have e (i : ℕ) : i ∈ (foldRows d (first B univ)).pool := by
        obtain ⟨a,ha⟩ := d.live i
        exact ⟨⟨a,mem_univ _,ha⟩,m i⟩
      exact ⟨fun i h => (m i ((label_stem d).mp h)).elim,fun i _ => e i,fun i _ _ => e i⟩
    obtain ⟨r,_,h⟩ := foldRows_lift d l
    exact ⟨r,h⟩
  lift _ _ l := foldRows_lift d l

/-- No independent choice of an embedded real: the image comprises
exactly the labels hit by the given source generic. -/
theorem foldRows_value (i : ℕ) :
    (foldRows_projection d).embed (value A univ i) = ⨆ a ∈ d.row i, value B univ a := by
  apply le_antisymm
  · apply Heyting.Regular.coe_le_coe.mp
    intro p h
    apply cone_le.mp
    refine cone_le_of_dense fun r rp => ?_
    have k : cone (foldRows d r) ≤ value A univ i :=
      (foldRows_projection d).cone_embed.mp ((cone_mono rp).trans (cone_le.mpr h))
    have ok : i ∈ possiblePoints (value A univ) (cone (foldRows d r)) :=
      fun e => cone_pos _ (bot_unique ((le_inf le_rfl k).trans_eq e))
    rw [possible] at ok
    rcases ok with m | m
    · obtain ⟨a,ha,ma⟩ := (label_stem d).mp m
      exact ⟨r,le_rfl,le_iSup_of_le a (le_iSup_of_le ma (decides ha))⟩
    obtain ⟨a,ha,ma⟩ := m.1
    obtain ⟨s,sr,e⟩ := take_point ha
    exact ⟨s,sr,le_iSup_of_le a (le_iSup_of_le ma (decides e))⟩
  refine iSup_le fun a => iSup_le fun ma => ?_
  refine iSup_le fun p => iSup_le fun m => (foldRows_projection d).cone_embed.mpr ?_
  exact decides ((label_stem d (p := p)).mpr ⟨a,m,ma⟩)

end InfinitaryCombinatorics.Forcing.MadMathias
