import InfinitaryCombinatorics.MAD.PsiCellRepair

/-!
# Countable stages under CH

Corral Rojas–Rodrigues–Ronchim, Proposition 7.9 and the construction
of Theorem E. Both coordinates grow. Every finite cell of the union
is already a cell at an earlier stage. Countability is needed to take
the next step, not to deduce maximality at the end.
-/

namespace InfinitaryCombinatorics.MADTheory.PsiRepair

open Set Cardinal

abbrev Bundle := Set (Set ℕ) × Set Pair

def glue (F : Set Bundle) : Bundle :=
  (⋃ b ∈ F, b.1, ⋃ b ∈ F, b.2)

variable {F : Set Bundle} {b : Bundle} {A : Set (Set ℕ)} {P : Set Pair}

theorem below_glue (h : b ∈ F) : b ≤ glue F :=
  ⟨fun _ m => mem_iUnion₂.mpr ⟨_,h,m⟩,fun _ m => mem_iUnion₂.mpr ⟨_,h,m⟩⟩

theorem cell_stage (ne : F.Nonempty) (dir : DirectedOn (· ≤ ·) F)
    {s : Set ℕ} (hs : Cell (glue F).2 s) : ∃ b ∈ F, Cell b.2 s := by
  induction hs with
  | all =>
    obtain ⟨j,m⟩ := ne
    exact ⟨j,m,.all⟩
  | yes _ m ih =>
    obtain ⟨j,hj,t⟩ := ih
    obtain ⟨k,hk,p⟩ := mem_iUnion₂.mp m
    obtain ⟨w,hw,l,r⟩ := dir j hj k hk
    exact ⟨w,hw,(t.mono l.2).yes (r.2 p)⟩
  | no _ m ih =>
    obtain ⟨j,hj,t⟩ := ih
    obtain ⟨k,hk,p⟩ := mem_iUnion₂.mp m
    obtain ⟨w,hw,l,r⟩ := dir j hj k hk
    exact ⟨w,hw,(t.mono l.2).no (r.2 p)⟩

theorem core_glue (ne : F.Nonempty) (dir : DirectedOn (· ≤ ·) F)
    (ok : ∀ b ∈ F, System b.1 b.2) :
    R0.AlmostDisjoint (glue F).1 ∧ Compatible (glue F).1 (glue F).2 ∧
      Good (glue F).1 (glue F).2 := by
  obtain ⟨o,ho⟩ := ne
  refine ⟨⟨(ok o ho).ad.1.mono (below_glue ho).1,?_,?_⟩,⟨?_,?_⟩,?_⟩
  · intro a ma
    obtain ⟨j,hj,m⟩ := mem_iUnion₂.mp ma
    exact (ok j hj).ad.2.1 a m
  · intro a ma b mb hne
    obtain ⟨j,hj,m⟩ := mem_iUnion₂.mp ma
    obtain ⟨k,hk,n⟩ := mem_iUnion₂.mp mb
    obtain ⟨w,hw,l,r⟩ := dir j hj k hk
    exact (ok w hw).ad.2.2 _ (l.1 m) _ (r.1 n) hne
  · intro p mp
    obtain ⟨j,hj,m⟩ := mem_iUnion₂.mp mp
    exact (ok j hj).tracks.1 _ m
  · intro a ma p mp
    obtain ⟨j,hj,m⟩ := mem_iUnion₂.mp ma
    obtain ⟨k,hk,n⟩ := mem_iUnion₂.mp mp
    obtain ⟨w,hw,l,r⟩ := dir j hj k hk
    exact (ok w hw).tracks.2 _ (l.1 m) _ (r.2 n)
  · intro s hs
    obtain ⟨j,hj,m⟩ := cell_stage ⟨o,ho⟩ dir hs
    exact (ok j hj).good.grow (below_glue hj).1 _ m

theorem system_glue (ne : F.Nonempty) (dir : DirectedOn (· ≤ ·) F)
    (ok : ∀ b ∈ F, System b.1 b.2) (cf : F.Countable) :
    System (glue F).1 (glue F).2 := by
  obtain ⟨ad,sep,g⟩ := core_glue ne dir ok
  exact ⟨ad,cf.biUnion (fun j hj => (ok j hj).ca),
    cf.biUnion (fun j hj => (ok j hj).cp),sep,g⟩

theorem System.start (ha : R0.AlmostDisjoint A) (hc : A.Countable) : System A ∅ := by
  refine ⟨ha,hc,countable_empty,⟨by simp,by simp⟩,?_⟩
  intro s hs fin
  cases hs with
  | all =>
    exact (ha.1 (fin.subset fun a m => ⟨m,by simpa using ha.2.1 a m⟩)).elim
  | yes _ h => exact h.elim
  | no _ h => exact h.elim

theorem stage_dir {I : Type} [LinearOrder I] {o : Bundle} {f : I → Bundle} {S : Set I}
    (h : ∀ i ∈ S, o ≤ f i ∧ ∀ j < i, f j ≤ f i) :
    DirectedOn (· ≤ ·) (insert o (f '' S)) := by
  rintro x (rfl | ⟨i,hi,rfl⟩) y (rfl | ⟨j,hj,rfl⟩)
  · exact ⟨_,mem_insert _ _,le_rfl,le_rfl⟩
  · exact ⟨_,Or.inr (mem_image_of_mem _ hj),(h j hj).1,le_rfl⟩
  · exact ⟨_,Or.inr (mem_image_of_mem _ hi),le_rfl,(h i hi).1⟩
  · rcases lt_trichotomy i j with he | rfl | he
    · exact ⟨_,Or.inr (mem_image_of_mem _ hj),(h j hj).2 i he,le_rfl⟩
    · exact ⟨_,Or.inr (mem_image_of_mem _ hi),le_rfl,le_rfl⟩
    exact ⟨_,Or.inr (mem_image_of_mem _ hi),le_rfl,(h i hi).2 j he⟩

def Total (P : Set Pair) := ∀ C, ∃ D, (C,D) ∈ P

theorem mad_of_total (ha : R0.AlmostDisjoint A) (h : Compatible A P)
    (g : Good A P) (tot : Total P) : MAD A := by
  refine ⟨ha,fun C hi => ?_⟩
  by_contra bad
  obtain ⟨D,m⟩ := tot C
  have empty : traces A D = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro a ⟨ma,hit⟩
    exact hit ((h.2 _ ma _ m).2 (not_infinite.mp fun hca => bad ⟨a,ma,hca⟩))
  have cell : Cell P D := by simpa using ((Cell.all (P := P)).yes m)
  have small := residual_finite (g D cell (by rw [empty]; exact finite_empty))
  exact hi ((show D.Finite by simpa [empty] using small).subset (h.1 _ m))

theorem total_system_ch (ch : (𝔠 : Cardinal.{0}) = ℵ₁) (ha : R0.AlmostDisjoint A) (hc : A.Countable) :
    ∃ B P, A ⊆ B ∧ R0.AlmostDisjoint B ∧ Compatible B P ∧ Good B P ∧ Total P := by
  classical
  obtain ⟨q,hq⟩ := continuum_schedule (Set ℕ) (by simp only [mk_set,mk_nat,two_power_aleph0,le_refl])
  let W : Bundle := (A,∅)
  have hW : System W.1 W.2 := System.start ha hc
  have pick (i : CIndex) (w : Bundle) : ∃ b : Bundle,
      System w.1 w.2 → w ≤ b ∧ System b.1 b.2 ∧ ∃ D, (q i,D) ∈ b.2 := by
    by_cases h : System w.1 w.2
    · obtain ⟨B,D,sub,_,done⟩ := h.extend (q i)
      exact ⟨(B,insert (q i,D) w.2),fun _ => ⟨⟨sub,subset_insert _ _⟩,done,D,mem_insert _ _⟩⟩
    exact ⟨w,fun hw => (h hw).elim⟩
  let f : CIndex → Bundle := wellFounded_lt.fix fun i v =>
    (pick i (glue (insert W (range (fun j : Iio i => v j.val j.property))))).choose
  let F (S : Set CIndex) := insert W (f '' S)
  let OK (i : CIndex) := (W ≤ f i ∧ ∀ j < i, f j ≤ f i) ∧
    System (f i).1 (f i).2 ∧ ∃ D, (q i,D) ∈ (f i).2
  have ok : ∀ i, OK i := by
    intro i
    refine wellFounded_lt.induction (C := OK) i ?_
    intro i ih
    have e : f i = (pick i (glue (F (Iio i)))).choose := by
      have eq : f i = (pick i (glue (insert W (range (fun j : Iio i => f j.val))))).choose :=
        WellFounded.fix_eq _ _ _
      rw [show range (fun j : Iio i => f j.val) = f '' Iio i by
        ext x
        exact ⟨fun ⟨j,h⟩ => ⟨_,j.property,h⟩,fun ⟨j,hj,h⟩ => ⟨⟨j,hj⟩,h⟩⟩] at eq
      exact eq
    have hi : #(Iio i) < 𝔠 := lt_ord.mp (Ordinal.typein_lt_self i)
    have small : (Iio i).Countable :=
      le_aleph0_iff_set_countable.mp (lt_aleph_one_iff.mp (hi.trans_eq ch))
    have ready : System (glue (F (Iio i))).1 (glue (F (Iio i))).2 := by
      refine system_glue ⟨W,mem_insert _ _⟩ (stage_dir (fun j hj => (ih j hj).1)) ?_
        ((small.image f).insert W)
      rintro b (rfl | ⟨j,hj,rfl⟩)
      · exact hW
      exact (ih j hj).2.1
    have hs := (pick i _).choose_spec ready
    rw [← e] at hs
    refine ⟨⟨le_trans (below_glue (mem_insert W (f '' Iio i))) hs.1,?_⟩,hs.2⟩
    intro j hj
    exact le_trans (below_glue (show f j ∈ F (Iio i) from Or.inr ⟨j,hj,rfl⟩)) hs.1
  have done : ∀ b ∈ F univ, System b.1 b.2 := by
    rintro b (rfl | ⟨j,_,rfl⟩)
    · exact hW
    exact (ok j).2.1
  obtain ⟨ad,sep,g⟩ := core_glue ⟨W,mem_insert _ _⟩ (stage_dir (fun j _ => (ok j).1)) done
  refine ⟨_,_,(below_glue (show W ∈ F univ from mem_insert _ _)).1,ad,sep,g,?_⟩
  intro C
  obtain ⟨i,rfl⟩ := hq C
  obtain ⟨D,m⟩ := (ok i).2.2
  exact ⟨D,(below_glue (show f i ∈ F univ from Or.inr (mem_image_of_mem _ (mem_univ _)))).2 m⟩

theorem separators_ch (ch : (𝔠 : Cardinal.{0}) = ℵ₁) (ha : R0.AlmostDisjoint A) (hc : A.Countable) :
    ∃ B, A ⊆ B ∧ MAD B ∧ ∀ C, ∃ D, C ⊆ D ∧ ∀ a ∈ B, Tracks a (C,D) := by
  obtain ⟨B,P,sub,ad,h,g,tot⟩ := total_system_ch ch ha hc
  refine ⟨B,sub,mad_of_total ad h g tot,fun C => ?_⟩
  obtain ⟨D,m⟩ := tot C
  exact ⟨D,h.1 _ m,fun a ha => h.2 _ ha _ m⟩

end InfinitaryCombinatorics.MADTheory.PsiRepair
