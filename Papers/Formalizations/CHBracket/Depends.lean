import Formalizations.CHBracket.Neighborhood

/-!
# The countable data determining a mixed condition

In addition to its declared support, record all input coordinates
read by the continuous functions and all ordinals used as values of
the partial collapses. This gives a countable set on which the whole
condition can be transported.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

@[ext]
structure Chip (i : Λ) where
  val : Λ
  below : val ≤ i

instance [OrderBot Λ] (i : Λ) : Inhabited (Chip i) := ⟨⟨⊥,bot_le⟩⟩

abbrev Iter (Λ : Type) [LinearOrder Λ] [OrderBot Λ] := Full (@Chip Λ _)

omit [LinearOrder Λ] in
theorem Flat.dependencies {Y : Type} {f : A Λ → Y} (h : Flat f) :
    ∃ S : Set Λ, S.Finite ∧ (∀ x y, EqOn x y S → f x = f y) ∧ (range f).Finite := by
  choose F m hm using fun x => box (B := {y | f y = f x}) (h x)
  let U (x : A Λ) := {y | Fits (F x) (fun i => clip (m x) (x i)) y}
  have u (x : A Λ) : U x ∈ 𝓝 x := Fits.near (fun _ _ => rfl)
  obtain ⟨T,_,sub⟩ := isCompact_univ.elim_nhds_subcover U fun _ _ => u _
  refine ⟨⋃ x ∈ (↑T : Set (A Λ)), (↑(F x) : Set Λ),
    T.finite_toSet.biUnion (fun _ _ => Finset.finite_toSet _),?_,?_⟩
  · intro x y e
    obtain ⟨z,hz,v⟩ := mem_iUnion₂.mp (sub (mem_univ x))
    have w : y ∈ U z := by
      intro i hi
      rw [← e (show i ∈ ⋃ a ∈ (↑T : Set (A Λ)), (↑(F a) : Set Λ)
        from mem_iUnion₂.mpr ⟨z,hz,hi⟩)]
      exact v i hi
    exact (hm z x v).trans (hm z y w).symm
  refine (T.finite_toSet.image f).subset ?_
  rintro _ ⟨x,rfl⟩
  obtain ⟨z,hz,v⟩ := mem_iUnion₂.mp (sub (mem_univ x))
  exact ⟨z,hz,(hm z x v).symm⟩

omit [LinearOrder Λ] in
theorem real_dependencies {f : A Λ → X} (h : Continuous f) :
    ∃ S : Set Λ, S.Countable ∧ ∀ x y, EqOn x y S → f x = f y := by
  choose S hs info using fun n => ((clip_flat n).comp h).dependencies
  refine ⟨⋃ n, S n,countable_iUnion fun n => (hs n).countable,fun x y e => funext fun n => ?_⟩
  exact Agree.of_clip ((info (n+1)).1 x y (e.mono (subset_iUnion _ _))) n (Nat.lt_succ_self n)

variable [OrderBot Λ]

structure Controls (p : Iter Λ) (S : Set Λ) : Prop where
  zero : ⊥ ∈ S
  supp : p.supp ⊆ S
  outputs : ∀ x y, EqOn x y S → EqOn (p.f x) (p.f y) S
  payments : ∀ x y, EqOn x y S → ∀ i ν, p.pay i ν x = p.pay i ν y
  values : ∀ i ν x, (p.pay i ν x).val ∈ S

namespace Controls
variable {p : Iter Λ} {S T : Set Λ}

theorem enlarge (h : Controls p S) (l : S ⊆ T) : Controls p T where
  zero := l h.zero
  supp := h.supp.trans l
  outputs x y e i hi := by
    by_cases k : i ∈ p.supp
    · exact h.outputs x y (e.mono l) (h.supp k)
    rw [p.fixed _ k,p.fixed _ k,e hi]
  payments x y e := h.payments _ _ (e.mono l)
  values _ _ _ := l (h.values _ _ _)

theorem exists_countable (p : Iter Λ) : ∃ S : Set Λ, S.Countable ∧ Controls p S := by
  have : Countable p.supp := p.small.to_subtype
  have : Countable p.dom := p.count.to_subtype
  let f (i : p.supp) (x : A Λ) := p.f x i.val
  choose S sm out using fun i : p.supp =>
    real_dependencies ((continuous_apply i.val).comp p.chart.cont)
  let g (a : p.dom) (x : A Λ) := (p.pay a.val.1 a.val.2 x).val
  have flat (a : p.dom) : Flat (g a) :=
    fun x => (p.flat _ _ x).mono fun _ e => congrArg Chip.val e
  choose T fin pf using fun a => (flat a).dependencies
  let R := p.supp ∪ (⋃ i, S i) ∪ (⋃ a, T a ∪ range (g a)) ∪ {⊥}
  have sr : R.Countable := ((p.small.union (countable_iUnion sm)).union
    (countable_iUnion fun a => (fin a).countable.union (pf a).2.countable)).union
      (countable_singleton _)
  have subS (i) : S i ⊆ R := (subset_iUnion S i).trans
    ((subset_union_right.trans subset_union_left).trans subset_union_left)
  have subT (a) : T a ∪ range (g a) ⊆ R :=
    (subset_iUnion (fun a => T a ∪ range (g a)) a).trans (subset_union_right.trans subset_union_left)
  refine ⟨R,sr,.inr rfl,fun _ h => .inl (.inl (.inl h)),?_,?_,?_⟩
  · intro x y e i hi
    by_cases k : i ∈ p.supp
    · exact out ⟨i,k⟩ x y (e.mono (subS _))
    rw [p.fixed _ k,p.fixed _ k,e hi]
  · intro x y e i ν
    by_cases l : (i,ν) ∈ p.dom
    · exact Chip.ext ((pf ⟨(i,ν),l⟩).1 x y (e.mono (subset_union_left.trans (subT _))))
    rw [p.unused _ _ l,p.unused _ _ l]
  intro i ν x
  by_cases l : (i,ν) ∈ p.dom
  · exact subT ⟨(i,ν),l⟩ (.inr (mem_range_self x))
  rw [p.unused _ _ l]
  exact .inr rfl

end Controls

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
