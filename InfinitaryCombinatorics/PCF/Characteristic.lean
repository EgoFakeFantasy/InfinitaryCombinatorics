import InfinitaryCombinatorics.PCF.GeneratorSystem

/-! Characteristic functions for the transitive generator argument in
PCFAlephOmega4/PcfProject/PcfTransitiveGenerators.lean. We only need
a least bound at the cuts reached by a simultaneous closure chain.
No assertion of exactness at every cut is required. -/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {τ : Cardinal.{u}}

/-- The closure of a seed under one operation on sections. Small factors
are ignored when taking the supremum. -/
theorem section_closure (hr : ∀ i, (a i).IsRegular) (hτ : τ.IsRegular) (hi : #I < τ)
    (seed : Section a) (F : Section a → Section a) (hf : ∀ r i, r i < F r i) :
    ∃ (r : Point τ → Section a) (c : Section a),
      (∀ i, τ < a i → seed i < c i) ∧ (∀ t i, τ < a i → F (r t) i < c i) ∧
      ∀ g : Section a, (∀ i, τ < a i → g i < c i) →
        ∃ t, ∀ i, τ < a i → g i < r t i := by
  classical
  letI := point_nonempty hτ
  letI := Cardinal.noMaxOrder hτ.aleph0_le
  have step (x : Point τ) (prev : ∀ y, y < x → Section a) :
      ∃ q : Section a, ∀ i, τ < a i →
        seed i ≤ q i ∧ ∀ y h, F (prev y h) i < q i := by
    have coord (i : I) : ∃ b : Point (a i), τ < a i →
        ∀ y h, F (prev y h) i < b := by
      by_cases h : τ < a i
      · obtain ⟨b,hb⟩ := strict_bound (hr i) ((initial_small x).trans h)
          (fun y : Iio x => F (prev y.val y.property) i)
        exact ⟨b,fun _ y hy => hb ⟨y,hy⟩⟩
      · exact ⟨seed i,fun ht => (h ht).elim⟩
    choose b hb using coord
    exact ⟨fun i => max (seed i) (b i),fun i h =>
      ⟨le_max_left _ _,fun y hy => (hb i h y hy).trans_le (le_max_right _ _)⟩⟩
  let r : Point τ → Section a := wellFounded_lt.fix fun x v => (step x v).choose
  have grow (x i) (h : τ < a i) : seed i ≤ r x i ∧ ∀ y < x, F (r y) i < r x i := by
    have he : r x = (step x (fun y _ => r y)).choose := WellFounded.fix_eq _ _ _
    rw [he]
    exact (step x (fun y _ => r y)).choose_spec i h
  have cut (i) : ∃ c : Point (a i), τ < a i →
      (∀ x, r x i < c) ∧ ∀ w < c, ∃ x, w < r x i := by
    by_cases h : τ < a i
    · obtain ⟨b,hb⟩ := strict_bound (hr i) ((mk_ord_toType _).trans_lt h) (fun t => r t i)
      obtain ⟨c,hc,hm⟩ := wellFounded_lt.has_min {z : Point (a i) | ∀ x, r x i ≤ z}
        ⟨b,fun x => (hb x).le⟩
      refine ⟨c,fun _ => ⟨fun x => ?_,fun w hw => ?_⟩⟩
      · obtain ⟨y,hy⟩ := exists_gt x
        exact (hf (r x) i).trans (((grow y i h).2 x hy).trans_le (hc y))
      · by_contra! hn
        exact hm w hn hw
    · exact ⟨seed i,fun h' => (h h').elim⟩
  choose c hc using cut
  obtain ⟨x⟩ := point_nonempty hτ
  refine ⟨r,c,fun i h => (grow x i h).1.trans_lt ((hc i h).1 x),?_,?_⟩
  · intro t i h
    obtain ⟨u,hu⟩ := exists_gt t
    exact ((grow u i h).2 t hu).trans ((hc i h).1 u)
  · intro g hg
    have aux (i) : ∃ t, τ < a i → g i < r t i := by
      by_cases h : τ < a i
      · obtain ⟨t,ht⟩ := (hc i h).2 _ (hg i h)
        exact ⟨t,fun _ => ht⟩
      · exact ⟨x,fun h' => (h h').elim⟩
    choose p hp using aux
    obtain ⟨t,ht⟩ := strict_bound hτ hi p
    exact ⟨t,fun i h => (hp i h).trans ((hf _ i).trans ((grow t i h).2 _ (ht i)))⟩

variable {J : I → Ideal I}
  (s : ∀ j, PointwiseStrictScale (frame a (J j)) (length (a j)))

def UpperAt (j : I) (x : Point (a j)) (v : Section a) :=
  ∀ y : Point (a j), y < x → (frame a (J j)).eventuallyPointwiseLt ((s j).seq y) v

def LeastAt (j : I) (x : Point (a j)) (v : Section a) :=
  UpperAt s j x v ∧ ∀ w, UpperAt s j x w → (frame a (J j)).eventuallyLe v w

include s in
theorem characteristic_agreement (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hτ : τ.IsRegular) (hi : #I < τ)
    (hJ : ∀ j, τ < a j → (J j).Eventually (fun i => τ < a i)) :
    ∃ f : ∀ j, Point (a j) → Section a, ∀ seed : Section a, ∃ c : Section a,
      (∀ i, τ < a i → seed i < c i) ∧
      ∀ j, τ < a j → (J j).Eventually (fun i => f j (c j) i = c i) := by
  classical
  let f (j) (x : Point (a j)) := if h : ∃ v, LeastAt s j x v then h.choose else
    (show Section a from (s j).seq x)
  refine ⟨f,fun seed => ?_⟩
  choose rank hRank using fun v : Section a => fun j => (s j).cofinal v
  have step (v : Section a) : ∃ q : Section a, (∀ i, v i < q i) ∧
      (∀ j i, q i > (s j).seq (v j) i) ∧ ∀ j, q j > rank v j := by
    obtain ⟨b,hb⟩ := section_bound hr hp (fun j => (s j).seq (v j))
    obtain ⟨q,hq⟩ := section_bound hr hp (fun _ => fun i =>
      max (v i) (max (b i) (rank v i)))
    exact ⟨q,fun i => (le_max_left _ _).trans_lt (hq i i),
      fun j i => (hb j i).trans ((le_max_left _ _).trans_lt
        ((le_max_right _ _).trans_lt (hq i i))),
      fun j => (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt (hq j j))⟩
  choose F hF hs hR using step
  obtain ⟨r,c,hseed,hnext,hco⟩ := section_closure hr hτ hi seed F hF
  refine ⟨c,hseed,fun j hj => ?_⟩
  have up : UpperAt s j (c j) c := by
    intro y hy
    let g : Section a := Function.update seed j y
    have hg (i) (h : τ < a i) : g i < c i := by
      by_cases he : i = j
      · subst i
        simpa [g] using hy
      · simpa [g,he] using hseed i h
    obtain ⟨t,ht⟩ := hco g hg
    have hlt : y < r t j := by simpa [g] using ht j hj
    apply (frame a (J j)).eventuallyPointwiseLt_trans ((s j).increasing hlt)
    exact (J j).eventually_mono (hJ j hj) fun i h => by
      have h' := (hs (r t) j i).trans (hnext t i h)
      exact ⟨h'.le,h'.not_ge⟩
  have least : LeastAt s j (c j) c := by
    refine ⟨up,fun w hw => ?_⟩
    let g : Section a := fun i => if w i < c i then w i else seed i
    obtain ⟨t,ht⟩ := hco g fun i h => by
      unfold g
      split
      · assumption
      · exact hseed i h
    have hb := hw (rank (r t) j) ((hR (r t) j).trans (hnext t j hj))
    apply (J j).eventually_mono ((J j).eventually_and (hJ j hj)
      ((J j).eventually_and (hRank (r t) j) hb))
    intro i h
    change c i ≤ w i
    exact le_of_not_gt fun hlt => h.2.2.2
      ((show w i < r t i by simpa only [g,if_pos hlt] using ht i h.1).le.trans h.2.1)
  have h : LeastAt s j (c j) (f j (c j)) := by
    unfold f
    rw [dif_pos (show ∃ v, LeastAt s j (c j) v from ⟨c,least⟩)]
    exact Classical.choose_spec _
  exact (J j).eventually_mono ((J j).eventually_and (h.2 _ least.1) (least.2 _ h.1))
    fun _ he => le_antisymm he.1 he.2

end InfinitaryCombinatorics.PCF
