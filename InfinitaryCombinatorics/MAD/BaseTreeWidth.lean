import InfinitaryCombinatorics.MAD.PsiForcingAxiom
import InfinitaryCombinatorics.MAD.PositiveDiagonal
import InfinitaryCombinatorics.Invariants.Cofinality

/-!
# Wide antichains in the infinite subsets of ω modulo finite

Specialized width and allocation steps of the base tree theorem of
Balcar–Pelant–Simon; compare Balcar–Doucha–Hrušák, arXiv:1211.3350,
Theorem 2.1. A single level must see continuum many incompatible
extensions of any prescribed condition. Distinct representatives
can then be chosen even when the continuum is singular.

As an application, the continuum forcing axiom implies 𝔥 = 𝔠.
No form of that axiom is assumed in the width or allocation lemmas.
-/

namespace InfinitaryCombinatorics.BaseTree
open Set Cardinal Invariants MADTheory

/-- The levels are indexed by the initial ordinal of 𝔥. -/
abbrev Height := distributivityNumber.ord.ToType

theorem smaller {κ : Cardinal.{0}} (i : κ.ord.ToType) : #(Iio i) < κ :=
  (mk_Iio_lt i (by rw [mk_ord_toType,Ordinal.type_toType])).trans_eq (mk_ord_toType _)

theorem aleph0_lt_height : ℵ₀ < distributivityNumber :=
  (aleph_one_le_iff.mp pseudo_bounds.1).trans_le (tower_bounds.1.trans tower_bounds.2)

theorem height_le_continuum : distributivityNumber ≤ 𝔠 :=
  distributivity_le_bounding.trans (bounding_le_dominating.trans dominating_le_continuum)

/-- Infinite refinements of individual members, not of finite unions. -/
def cones (A : Set (Set ℕ)) : Set (Set ℕ) :=
  {x | x.Infinite ∧ ∃ a ∈ A, AlmostSubset x a}

theorem cones_dense {A : Set (Set ℕ)} (h : MaximalOn A univ) :
    DenseOpen (cones A) := by
  refine ⟨fun _ hx => hx.1,?_,?_⟩
  · rintro x ⟨_,a,ha,hx⟩ y hy hs
    exact ⟨hy,a,ha,hs.trans hx⟩
  · intro x hx
    obtain ⟨a,ha,hi⟩ := (maximalOn_univ_iff.mp h).2 x hx
    exact ⟨x ∩ a,⟨hi,a,ha,almostSubset_of_subset inter_subset_right⟩,inter_subset_left⟩

theorem shared {F : Set (Set ℕ)} (h : ADFamily F) {a b x : Set ℕ}
    (ha : a ∈ F) (hb : b ∈ F) (hx : x.Infinite)
    (hs : AlmostSubset x a) (ht : AlmostSubset x b) : a = b :=
  by_contradiction fun ne => (hs.inter ht).infinite hx (h.2 a ha b hb ne)

/-- Simultaneous refinement of fewer than 𝔥 dense open sets. -/
theorem common_dense {ι : Type} (hs : #ι < distributivityNumber)
    {D : ι → Set (Set ℕ)} (hd : ∀ i, DenseOpen (D i)) :
    DenseOpen {x : Set ℕ | x.Infinite ∧ ∀ i, x ∈ D i} := by
  refine ⟨fun _ hx => hx.1, fun x hx y hy e => ⟨hy,fun i =>
    (hd i).2.1 x (hx.2 i) y hy e⟩, ?_⟩
  intro x hx
  obtain ⟨y,hy,he,hm⟩ := (distributes_iff _).mpr (le_refl distributivityNumber)
    (range D) (mk_range_le.trans_lt hs) (forall_mem_range.mpr hd) x hx
  exact ⟨y,⟨hy,fun i => hm _ (mem_range_self i)⟩,he⟩

/-- Successive refinements of an antichain obstruction. The initial
antichains need not refine one another. -/
theorem splitting_rows :
    ∃ A : Height → Set (Set ℕ), (∀ i, MaximalOn (A i) univ) ∧
      ∀ X : Set ℕ, X.Infinite → ∃ (i : Height) (a : Bool → Set ℕ),
        (∀ t, a t ∈ A i) ∧ Function.Injective a ∧ ∀ t, (X ∩ a t).Infinite := by
  classical
  obtain ⟨D,hd,he⟩ := minimumSize_attained ⟨_,splitting_distributivity R0.splitting_univ⟩
  obtain ⟨e⟩ := Cardinal.eq.mp ((mk_ord_toType distributivityNumber).trans he.symm)
  choose A ha hm using fun i : Height => (hd.1 _ (e i).property).modFinDense.maximal
  refine ⟨A,hm,fun X hx => ?_⟩
  have miss : ∃ i : Height, X ∉ (e i).val := by
    by_contra! h
    apply hd.2
    refine ⟨X,hx,fun d hdm => ?_⟩
    obtain ⟨i,hi⟩ := e.surjective ⟨d,hdm⟩
    simpa only [hi] using h i
  obtain ⟨i,hi⟩ := miss
  obtain ⟨a,ham,hxa⟩ := (maximalOn_univ_iff.mp (hm i)).2 X hx
  have rest : (X \ a).Infinite := fun h =>
    hi ((hd.1 _ (e i).property).2.1 _ (ha i ham) X hx h)
  obtain ⟨b,hbm,hxb⟩ := (maximalOn_univ_iff.mp (hm i)).2 _ rest
  have ne : a ≠ b := by
    rintro rfl
    exact hxb (by simp)
  refine ⟨i,fun t => if t then b else a,?_,?_,?_⟩
  · rintro (_|_)
    · exact ham
    · exact hbm
  · rintro (_|_) (_|_) h
    · rfl
    · exact (ne h).elim
    · exact (ne h.symm).elim
    · rfl
  · rintro (_|_)
    · exact hxa
    · exact hxb.mono (inter_subset_inter_left _ diff_subset)


/-- A common bound for a countable list of levels. -/
theorem bound {ι : Type} [Countable ι] (f : ι → Height) :
    ∃ i, ∀ t, f t < i := by
  by_contra! hn
  have co : IsCofinal (range f) := by
    intro i
    obtain ⟨t,ht⟩ := hn i
    exact ⟨_,mem_range_self t,ht⟩
  have h := (Order.cof_le co).trans (le_aleph0_iff_set_countable.mpr (countable_range _))
  simp only [Height,Ordinal.cof_toType,distributivity_regular.cof_ord] at h
  exact aleph0_lt_height.not_ge h

private abbrev Condition := {x : Set ℕ // x.Infinite}

private def word (z : ℕ → Bool) : ℕ → List Bool
  | 0 => []
  | n+1 => z n :: word z n

private theorem word_agree {z w : ℕ → Bool} (n : ℕ) (h : ∀ k < n, z k = w k) :
    word z n = word w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [word,word,h n (by omega),ih (fun k hk => h k (by omega))]

/-- Every condition meets continuum many members of a *single* row.
Build a binary tree of literal refinements, bound all its splitting
levels at once and read the paths in a common refinement. -/
theorem wide_rows :
    ∃ B : Height → Set (Set ℕ), (∀ i, MaximalOn (B i) univ) ∧
      ∀ X : Set ℕ, X.Infinite → ∃ j, #{b ∈ B j | (X ∩ b).Infinite} = 𝔠 := by
  classical
  obtain ⟨A,ha,split⟩ := splitting_rows
  have step (j : Height) : ∃ F : Set (Set ℕ), MaximalOn F univ ∧
      ∀ b ∈ F, ∀ i < j, b ∈ cones (A i) := by
    have hd := common_dense (smaller j) (D := fun i : Iio j => cones (A i.val))
      (fun i => cones_dense (ha i.val))
    obtain ⟨F,hf,hm⟩ := hd.modFinDense.maximal
    exact ⟨F,hm,fun b hb i hi => (hf hb).2 ⟨i,hi⟩⟩
  choose B hb hr using step
  refine ⟨B,hb,fun X hx => ?_⟩
  choose i a ham hai hi using fun x : Condition => split x.val x.property
  let u : List Bool → Condition := List.rec (motive := fun _ => Condition) ⟨X,hx⟩
    (fun t _ x => ⟨x.val ∩ a x t,hi x t⟩)
  obtain ⟨j,hj⟩ := bound (fun s => i (u s))
  have path (z : ℕ → Bool) :
      ∃ b ∈ B j, (X ∩ b).Infinite ∧
        ∀ n, AlmostSubset b (a (u (word z n)) (z n)) := by
    let Q (n : ℕ) := (u (word z n)).val
    have hQ : Antitone Q :=
      antitone_nat_of_succ_le fun _ => inter_subset_left
    obtain ⟨p,hp,hsub⟩ := diagonal_infinite hQ (fun n => (u (word z n)).property)
    obtain ⟨b,hbm,hpb⟩ := (maximalOn_univ_iff.mp (hb j)).2 _ hp
    have hs (n) : AlmostSubset (p ∩ b) (Q n) :=
      (almostSubset_of_subset inter_subset_left).trans (hsub n)
    have hb' : AlmostSubset (p ∩ b) b := almostSubset_of_subset inter_subset_right
    refine ⟨b,hbm,((hs 0).inter hb').infinite hpb,fun n => ?_⟩
    obtain ⟨c,hc,hbc⟩ := (hr j b hbm _ (hj (word z n))).2
    have eq := shared (maximalOn_univ_iff.mp (ha _)).1 hc (ham _ (z n)) hpb
      (hb'.trans hbc) ((hs (n+1)).trans (almostSubset_of_subset inter_subset_right))
    exact eq ▸ hbc
  choose b hbm hbi hbs using path
  have inj : Function.Injective b := by
    intro z w e
    by_contra ne
    have dif : ∃ n, z n ≠ w n := by_contradiction fun h =>
      ne (funext fun n => by_contradiction fun hn => h ⟨n,hn⟩)
    let n := Nat.find dif
    have ws : word z n = word w n :=
      word_agree n fun _ h => not_not.mp (Nat.find_min dif h)
    have k := hbs w n
    rw [← ws,← e] at k
    exact Nat.find_spec dif (hai (u (word z n))
      (shared (maximalOn_univ_iff.mp (ha _)).1 (ham _ _) (ham _ _)
        ((maximalOn_univ_iff.mp (hb j)).1.1 _ (hbm z)) (hbs z n) k))
  let f : (ℕ → Bool) → {b ∈ B j | (X ∩ b).Infinite} :=
    fun z => ⟨b z,hbm z,hbi z⟩
  have lo := mk_le_of_injective (f := f) (fun _ _ eq => inj (congrArg Subtype.val eq))
  rw [mk_arrow,lift_id,lift_id,mk_nat,mk_bool] at lo
  exact ⟨j,le_antisymm ((mk_set_le _).trans_eq mk_set_nat) lo⟩


/-- Distinct representatives for ≤ 𝔠 many sets, each of cardinality 𝔠.
At any stage the *entire* initial segment is small, with no regularity
requirement on the continuum. -/
theorem representatives {ι : Type} [Nonempty ι] (hi : #ι ≤ 𝔠)
    {L : ι → Set (Set ℕ)} (hl : ∀ i, #(L i) = 𝔠) :
    ∃ f : ι → Set ℕ, Function.Injective f ∧ ∀ i, f i ∈ L i := by
  classical
  obtain ⟨e,he⟩ := continuum_schedule ι hi
  have pick (i : CIndex) (s : Iio i → Set ℕ) : ∃ x ∈ L (e i), x ∉ range s := by
    by_contra! h
    have hle : #(L (e i)) ≤ #(range s) := mk_le_mk_of_subset (fun x hx => h x hx)
    exact (smaller i).not_ge ((hl (e i)).ge.trans (hle.trans mk_range_le))
  let b : CIndex → Set ℕ :=
    wellFounded_lt.fix fun i v => (pick i fun t => v t.val t.property).choose
  have ok (i : CIndex) : b i ∈ L (e i) ∧ b i ∉ range (fun t : Iio i => b t.val) := by
    have eq : b i = (pick i (fun t => b t.val)).choose := WellFounded.fix_eq _ _ _
    rw [eq]
    exact (pick i _).choose_spec
  have hne {i j : CIndex} (lt : i < j) : b i ≠ b j :=
    fun h => (ok j).2 ⟨⟨i,lt⟩,h⟩
  have inj : Function.Injective b := by
    intro i j h
    rcases lt_trichotomy i j with lt|eq|gt
    · exact (hne lt h).elim
    · exact eq
    · exact (hne gt h.symm).elim
  choose g hg using he
  refine ⟨b ∘ g, inj.comp (show Function.LeftInverse e g from hg).injective,fun i => ?_⟩
  simpa only [Function.comp_apply,hg] using (ok (g i)).1

/-- Allocate a different row member to each condition and each color.
One row per condition suffices for all colors at once. -/
theorem allocation :
    ∃ (B : Height → Set (Set ℕ)) (j : Set ℕ → Height) (f : Set ℕ × Set ℕ → Set ℕ),
      (∀ i, MaximalOn (B i) univ) ∧ Function.Injective f ∧
      ∀ X : Set ℕ, X.Infinite → ∀ z, f (X,z) ∈ B (j X) ∧ (X ∩ f (X,z)).Infinite := by
  classical
  obtain ⟨B,hb,h⟩ := wide_rows
  let s (X : Set ℕ) := if X.Infinite then X else univ
  have hs (X) : (s X).Infinite := by
    unfold s
    split
    · assumption
    · exact infinite_univ
  choose j hj using fun X => h _ (hs X)
  have m : #(Set ℕ × Set ℕ) ≤ 𝔠 := by
    rw [mk_prod,lift_id,mk_set_nat,mul_eq_self aleph0_lt_continuum.le]
  obtain ⟨f,hf,hm⟩ := representatives (L := fun p =>
      {b ∈ B (j p.1) | (s p.1 ∩ b).Infinite}) m (fun p => hj p.1)
  refine ⟨B,j,f,hb,hf,fun X hx z => ?_⟩
  simpa only [s,if_pos hx] using! hm (X,z)

/-- A filter meeting the color requirements picks distinct levels.
Thus FA at the continuum entails full distributivity below it. -/
theorem fa_height (h : ModFinFA (Set ℕ)) : distributivityNumber = 𝔠 := by
  obtain ⟨B,j,f,hb,hf,hm⟩ := allocation
  let E (z : Set ℕ) := {a | ∃ X : Set ℕ, X.Infinite ∧ a = X ∩ f (X,z)}
  have he (z) : ModFinDense (E z) := by
    refine ⟨?_,fun X hx =>
      ⟨_,⟨X,hx,rfl⟩,almostSubset_of_subset inter_subset_left⟩⟩
    rintro _ ⟨X,hx,rfl⟩
    exact (hm X hx z).2
  obtain ⟨G,hg,hg'⟩ := h E he
  have pick (z) : ∃ X : Set ℕ, X.Infinite ∧ f (X,z) ∈ G := by
    obtain ⟨_,⟨X,hx,rfl⟩,ha⟩ := hg' z
    exact ⟨X,hx,hg.2.2.1 _ ha _ (almostSubset_of_subset inter_subset_right)⟩
  choose X hx hxg using pick
  have inj : Function.Injective (j ∘ X) := by
    intro w z eq
    obtain ⟨c,hc,hw,hz⟩ := hg.2.2.2 _ (hxg w) _ (hxg z)
    have e : j (X w) = j (X z) := eq
    have hw' := (hm _ (hx w) w).1
    rw [e] at hw'
    exact congrArg Prod.snd (hf (shared (maximalOn_univ_iff.mp (hb _)).1 hw'
      (hm _ (hx z) z).1 (hg.2.1 _ hc) hw hz))
  exact le_antisymm height_le_continuum
    (mk_set_nat.ge.trans ((mk_le_of_injective inj).trans_eq (mk_ord_toType _)))

end InfinitaryCombinatorics.BaseTree

namespace InfinitaryCombinatorics.TBE.PsiSpace
open Set Cardinal Invariants

/-- Hrušák et al., *Pseudocompactness of hyperspaces*, Theorem 4.2;
the witness here has size continuum, using the dense-set coding. -/
theorem bad_hyperspace_of_gap (h : distributivityNumber < 𝔠) :
    ∃ M : Set (Set ℕ), MAD M ∧ #M = 𝔠 ∧ ¬ Pseudocompact (Exp (PsiSpace M)) := by
  by_contra! hn
  exact h.ne (BaseTree.fa_height (continuum_FA_iff.mpr (large_hyperspaces_iff.mp hn)))

end InfinitaryCombinatorics.TBE.PsiSpace
