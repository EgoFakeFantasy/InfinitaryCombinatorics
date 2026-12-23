import Formalizations.UniversalNull.TableShift

/-! Install the label at each pin and transfer the whole residual forest
to the complementary pieces of one table. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open Set Filter KeyFiltration DiagonalDensity

variable {ι : Type*} {Z : Type*} [TopologicalSpace Z]

def seen (x : World Z) (y : Input) (t : Label Z) : Prop :=
  ∃ c, y ∈ cyl c ∧ x ∈ mark t c

theorem seen_local {x w : World Z} {y : Input} {t : Label Z} {d : Cell}
    (h : ∀ z ∈ cyl d, x.val z = w.val z) (hy : y ∈ cyl d) (e : seen x y t) :
    seen w y t := by
  obtain ⟨c,hc,a⟩ := e
  obtain ⟨n,f,g⟩ := ((slot_basis c y hc).and (slot_basis d y hy)).exists
  refine ⟨slot n y,rfl,fun z hz => ?_⟩
  rw [← h z (g hz)]
  exact a z (f hz)

theorem seen_move (g : Move) (x : World Z) (y : Input) (t : Label Z) :
    seen (g • x) (g • y) t ↔ seen x y t := by
  have h (k : Move) (w : World Z) (z : Input) (a : seen w z t) :
      seen (k • w) (k • z) t := by
    obtain ⟨c,hc,e⟩ := a
    obtain ⟨b,d,_,inc,hit,act⟩ := pieces (Z := Z) k c z hc
    exact ⟨d,hit,act t w (mark_refine t c b inc e)⟩
  exact ⟨fun e => by simpa using h g⁻¹ _ _ e,h _ _ _⟩

theorem install {c : ι → Cell} (hc : Apart c) {d : ℕ → Cell}
    (hd : Apart d) (cover : support d = (support c)ᶜ)
    (x : World Z) (p : ι → Z) :
    ∃ w : World Z, (∀ i, ∀ y ∈ cyl (c i), w.val y = p i) ∧
      (∀ y, w.val (rekey d y) = x.val y) ∧
      (∀ i, ∀ y ∈ cyl (c i), ∀ t, seen w y t ↔ p i ∈ t.val) ∧
      ∀ y t, seen w (rekey d y) t ↔ seen x y t := by
  classical
  have rangeEq := (rekey_range d).trans cover
  have pick (y : Input) : ∃ z : Z, (∀ i, y ∈ cyl (c i) → z = p i) ∧
      ∀ a, rekey d a = y → z = x.val a := by
    by_cases h : y ∈ support c
    · have no : y ∉ range (rekey d) := by rw [rangeEq]; exact not_not.mpr h
      obtain ⟨i,e⟩ := mem_iUnion.mp h
      refine ⟨p i,fun j f => ?_,fun a ha => (no ⟨a,ha⟩).elim⟩
      exact congrArg p (Classical.byContradiction fun ne => disjoint_left.mp (hc ne) e f)
    obtain ⟨a,rfl⟩ := (show y ∈ range (rekey d) by rw [rangeEq]; exact h)
    exact ⟨x.val a,fun i e => (h (mem_iUnion.mpr ⟨i,e⟩)).elim,
      fun b eq => congrArg x.val ((rekey_embedding hd).injective eq).symm⟩
  choose f pin trans using pick
  let w : World Z := ⟨f⟩
  have same (a) : w.val (rekey d a) = x.val a := trans _ a rfl
  refine ⟨w,fun i y e => pin y i e,same,?_,?_⟩
  · intro i y hy t
    constructor
    · rintro ⟨b,hb,e⟩
      rw [← pin y i hy]
      exact e y hb
    intro h
    refine ⟨c i,hy,fun z hz => ?_⟩
    change f z ∈ t.val
    rw [pin z i hz]
    exact h
  intro y t
  obtain ⟨g,hg,back⟩ := transport (root y.1) (d y.1)
  have eq (z) (hz : z ∈ cyl (root y.1)) : g • z = rekey d z := by
    rw [hg z hz]
    unfold rekey
    rw [(mem_root _ _).mp hz]
    rfl
  have localEq (z) (hz : z ∈ cyl (d y.1)) : w.val z = (g • x).val z := by
    have a := same (g⁻¹ • z)
    rw [← eq _ (back z hz),smul_inv_smul] at a
    exact a
  have h : rekey d y ∈ cyl (d y.1) := put_mem _ _
  have r : seen w (rekey d y) t ↔ seen (g • x) (rekey d y) t :=
    ⟨seen_local localEq h,seen_local (fun z e => (localEq z e).symm) h⟩
  rw [r,← eq y ((mem_root _ _).mpr rfl),seen_move]

/-- A separate residual set for each old label is sufficient. -/
theorem seen_decides (t : Label Z) :
    ∀ᶠ x in residual (World Z), ∀ y, seen x y t ↔ x.val y ∈ t.val := by
  let D := {v : Unit → Label Z | (v ()).val ⊆ t.val ∨ (v ()).val ⊆ t.valᶜ}
  have dense : ProductDense D := by
    intro u hu
    by_cases h : ((u ()).val ∩ t.val).Nonempty
    · let s : Label Z := ⟨_,(u ()).property.inter t.property⟩
      exact ⟨fun _ => s,Or.inl inter_subset_right,fun i => by cases i; exact ⟨h,inter_subset_left⟩⟩
    exact ⟨u,Or.inr (fun y hy e => h ⟨y,hy,e⟩),fun i => ⟨hu i,Subset.rfl⟩⟩
  filter_upwards [hit_distinct dense] with x hx
  intro y
  constructor
  · rintro ⟨_,h,k⟩; exact k y h
  intro e
  obtain ⟨v,hv,h⟩ := hx (fun _ => y) (fun _ _ _ => Subsingleton.elim _ _)
  obtain ⟨d,hd,k⟩ := h ()
  rcases hv with m|m
  · exact ⟨d,hd,fun z hz => m (k z hz)⟩
  exact (m (k y hd) e).elim


theorem transfer_box {d : ℕ → Cell} (fin : ∀ k, {i | (d i).2.1 = k}.Finite)
    (q : Box Z) : ∃ p : Box Z, ∀ y, p.row y = q.row (rekey d y) := by
  have h : (⋃ k : Fin q.width, {i | (d i).2.1 = k.val}).Finite :=
    Set.finite_iUnion fun k => fin k.val
  obtain ⟨m,hm⟩ := h.bddAbove
  have away (y : Input) (hy : m+1 ≤ y.1) : q.row (rekey d y) = univ := by
    apply q.away
    change q.width ≤ (d y.1).2.1
    by_contra! lt
    have a : y.1 ≤ m := hm (mem_iUnion.mpr ⟨⟨_,lt⟩,rfl⟩)
    omega
  have stable (y z : Input) (e : KeyFiltration.code q.depth y = KeyFiltration.code q.depth z) :
      q.row (rekey d y) = q.row (rekey d z) := by
    apply q.const
    have k := congrArg Prod.fst e
    change y.1 = z.1 at k
    unfold rekey
    rw [k]
    refine Prod.ext rfl ?_
    funext i
    change (put (d z.1) y.2).2 i = (put (d z.1) z.2).2 i
    unfold put
    dsimp only
    split
    · rfl
    exact congrFun (congrArg Prod.snd e) ⟨i.val - (d z.1).1,by omega⟩
  exact ⟨⟨fun y => q.row (rekey d y),fun y => q.cl _,m+1,q.depth,away,stable⟩,fun y => rfl⟩

/-- A positive box whose labels are constant on each pin pulls back
to one positive rectangle of forests and pin labels. -/
theorem install_positive {c : ι → Cell} {d : ℕ → Cell}
    (cover : support d = (support c)ᶜ) (fin : ∀ k, {i | (d i).2.1 = k}.Finite)
    (q : Box Z) (ne : q.region.Nonempty) (t : ι → Label Z)
    (rows : ∀ i, ∀ y ∈ cyl (c i), q.row y = (t i).val) :
    (∀ i, (t i).val.Nonempty) ∧ ∃ V ∈ basics Z, ∀ x ∈ V, ∀ p : ι → Z,
      (∀ i, p i ∈ (t i).val) → ∀ w : World Z,
      (∀ i, ∀ y ∈ cyl (c i), w.val y = p i) →
      (∀ y, w.val (rekey d y) = x.val y) → w ∈ q.region := by
  obtain ⟨z,hz⟩ := ne
  constructor
  · intro i
    have h := put_mem (c i) (fun _ => false)
    rw [← rows i _ h]
    exact ⟨_,hz _⟩
  obtain ⟨v,hv⟩ := transfer_box fin q
  have n : v.region.Nonempty := by
    refine ⟨⟨fun y => z.val (rekey d y)⟩,fun y => ?_⟩
    rw [hv]
    exact hz _
  refine ⟨v.region,⟨v,rfl,n⟩,?_⟩
  intro x hx p hp w pin trans y
  by_cases h : y ∈ support c
  · obtain ⟨i,e⟩ := mem_iUnion.mp h
    rw [pin i y e,rows i y e]
    exact hp i
  obtain ⟨a,rfl⟩ := (show y ∈ range (rekey d) by rw [rekey_range,cover]; exact h)
  rw [trans,← hv]
  exact hx a

open MeasureTheory

/-- All joint tests of the pin and complementary readings are carried
by the same installed forest. The last coordinates may be dependent. -/
theorem forward_tests {c : ι → Cell} (hc : Apart c) {d : ℕ → Cell}
    (hd : Apart d) (cover : support d = (support c)ᶜ)
    (x : World Z) (p : ι → Z) :
    ∃ w : World Z, (∀ i, ∀ y ∈ cyl (c i), w.val y = p i) ∧
      (∀ y, w.val (rekey d y) = x.val y) ∧
      ∀ (G E : Type*) [Countable G] (f : G → ι) (ν : Measure (G → Input)) [IsProbabilityMeasure ν]
        (μ : Measure (E → Input)) [IsProbabilityMeasure μ],
      ν (rectangle (c ∘ f)) = 1 → ∀ H : Set (E → Input),
      ∀ test : (G → Label Z → Prop) → (E → Label Z → Prop) → Prop,
      ν.prod μ {v | v.2 ∈ H ∧ test (fun i => seen w (v.1 i))
        (fun j => seen w (rekey d (v.2 j)))} =
      μ {y | y ∈ H ∧ test (fun i t => p (f i) ∈ t.val) (fun j => seen x (y j))} := by
  obtain ⟨w,pin,trans,a,b⟩ := install hc hd cover x p
  refine ⟨w,pin,trans,?_⟩
  intro G E _ f ν _ μ _ h H test
  let W := {y : E → Input | y ∈ H ∧ test (fun i t => p (f i) ∈ t.val) (fun j => seen x (y j))}
  have full : ∀ᵐ z ∂ν, z ∈ rectangle (c ∘ f) := by
    apply mem_ae_iff.mpr
    exact (prob_compl_eq_zero_iff (MeasurableSet.univ_pi fun _ => cyl_measurable _)).mpr h
  have lift : ∀ᵐ v ∂ν.prod μ, v.1 ∈ rectangle (c ∘ f) :=
    (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := μ)).tendsto_ae.eventually full
  have eq : ν.prod μ (univ ×ˢ W) = μ W := by rw [Measure.prod_prod,measure_univ,one_mul]
  refine Eq.trans (measure_congr ?_) eq
  apply eventuallyEqSet_iff.mpr
  filter_upwards [lift] with v hv
  have e : (fun i => seen w (v.1 i)) = (fun i t => p (f i) ∈ t.val) :=
    funext fun i => funext fun t => propext (a _ _ (hv i (mem_univ _)) t)
  have l : (fun j => seen w (rekey d (v.2 j))) = fun j => seen x (v.2 j) :=
    funext fun j => funext fun t => propext (b _ _)
  simp only [mem_ofPred_eq,mem_prod,mem_univ,true_and,W,e,l]

theorem reverse_tests {J : Type*} [Countable J] (t : J → Label Z) :
    ∀ᶠ x in residual (World Z), ∀ b : Input, ∀ (E : Type*) (μ : Measure (E → Input))
      (H : Set (E → Input)) (test : (J → Prop) → (E → Label Z → Prop) → Prop),
      μ {y | y ∈ H ∧ test (fun j => seen x b (t j)) (fun i => seen x (y i))} =
      μ {y | y ∈ H ∧ test (fun j => x.val b ∈ (t j).val) (fun i => seen x (y i))} := by
  filter_upwards [eventually_countable_forall.mpr fun j => seen_decides (t j)] with x hx
  intro b E μ H test
  have eq := funext fun j => propext (hx j b)
  rw [eq]

/-- At birth the table can cover the prescribed region exactly, while
meeting the requested mesh and respecting the given forest condition. -/
theorem fine_table [Fintype ι] (b : Measure Bool) [IsProbabilityMeasure b]
    (a : Measure ℕ) [IsProbabilityMeasure a] (hb : ∀ i, 0 < b {i})
    (r : ι → Cell) (ne : (support r).Nonempty) (q : Box Z)
    {ε : ENNReal} (pos : 0 < ε) :
    ∃ (n : ℕ) (c : Fin n → Cell) (t : Fin n → Label Z), 0 < n ∧
      Apart c ∧ support c = support r ∧ (∀ i, law b a (cyl (c i)) < ε) ∧
      ∀ i, ∀ y ∈ cyl (c i), q.row y = (t i).val := by
  classical
  let u := max (b {true}) (b {false})
  have small (i : Bool) : b {i} < 1 := by
    apply lt_of_le_of_ne prob_le_one
    intro e
    have h := (prob_compl_eq_zero_iff (μ := b) (measurableSet_singleton i)).mpr e
    exact (hb (!i)).ne' (measure_mono_null (by cases i <;> simp) h)
  have hu : u < 1 := max_lt (small _) (small _)
  let l := Finset.univ.sup fun i => (r i).1
  obtain ⟨k,hk,hε⟩ := ((eventually_ge_atTop (max l q.depth)).and
    ((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hu).eventually (gt_mem_nhds pos))).exists
  let m := Finset.univ.sup (fun i => (r i).2.1) + 1
  let J := {p : Fin m × (Fin k → Bool) // ∃ y ∈ support r,
    KeyFiltration.code k y = (p.1.val,p.2)}
  have index (y) (hy : y ∈ support r) : ∃ j : J, KeyFiltration.code k y =
      (j.val.1.val,j.val.2) := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    have h : y.1 < m := by
      rw [key_of_mem hi]
      exact Nat.lt_succ_of_le (Finset.le_sup (f := fun j => (r j).2.1) (Finset.mem_univ i))
    exact ⟨⟨(⟨y.1,h⟩,(KeyFiltration.code k y).2),y,mem_iUnion.mpr ⟨i,hi⟩,rfl⟩,rfl⟩
  obtain ⟨x,hx⟩ := ne
  obtain ⟨j,_⟩ := index x hx
  let e := (Fintype.equivFin J).symm
  let c := fun i => (⟨k,(e i).val.1.val,(e i).val.2⟩ : Cell)
  choose z hz eq using fun i => (e i).property
  have rel (i) (y) (h : y ∈ cyl (c i)) : KeyFiltration.code k y = KeyFiltration.code k (z i) :=
    (show KeyFiltration.code k y = (c i).2 from h).trans (eq i).symm
  refine ⟨_,c,fun i => ⟨_,q.cl (z i)⟩,Fintype.card_pos_iff.mpr ⟨j⟩,?_,?_,?_,?_⟩
  · intro i j h
    apply disjoint_left.mpr
    intro y a b
    have u := (show KeyFiltration.code k y = (c i).2 from a).symm.trans b
    have v := congrArg Prod.snd u
    exact h (e.injective (Subtype.ext (Prod.ext (Fin.ext (congrArg Prod.fst u)) v)))
  · ext y
    constructor
    · intro h
      obtain ⟨i,a⟩ := mem_iUnion.mp h
      obtain ⟨s,hs⟩ := mem_iUnion.mp (hz i)
      have le : (r s).1 ≤ k := le_trans (Finset.le_sup (f := fun j => (r j).1) (Finset.mem_univ s))
        ((le_max_left _ _).trans hk)
      exact mem_iUnion.mpr ⟨s,(truncate le (rel i y a)).trans hs⟩
    intro h
    obtain ⟨j,hj⟩ := index y h
    obtain ⟨i,ei⟩ := e.surjective j
    apply mem_iUnion.mpr
    refine ⟨i,?_⟩
    change KeyFiltration.code k y = ((e i).val.1.val,(e i).val.2)
    rwa [ei]
  · intro i
    rw [cylinder_mass]
    apply lt_of_le_of_lt _ hε
    calc
      _ ≤ 1 * ∏ _i : Fin k, u := by
        apply mul_le_mul' prob_le_one
        apply Finset.prod_le_prod
        intro j _
        cases (c i).2.2 j
        · exact le_max_right _ _
        · exact le_max_left _ _
      _ = u^k := by simp
  exact fun i y h => q.const _ _ (truncate ((le_max_right _ _).trans hk) (rel i y h))

theorem positive_table [Fintype ι] (b : Measure Bool) [IsProbabilityMeasure b]
    (a : Measure ℕ) [IsProbabilityMeasure a] (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})
    (r : ι → Cell) (ne : (support r).Nonempty) (q : Box Z) (hq : q.region.Nonempty)
    {ε : ENNReal} (pos : 0 < ε) :
    ∃ (n : ℕ) (c : Fin n → Cell) (d : ℕ → Cell) (t : Fin n → Label Z),
      0 < n ∧ Apart c ∧ support c = support r ∧ (∀ i, law b a (cyl (c i)) < ε) ∧
      MeasurableEmbedding (rekey d) ∧ range (rekey d) = (support c)ᶜ ∧
      QuasiMeasurePreserving (rekey d) (law b a) (law b a) ∧
      (∀ i, (t i).val.Nonempty) ∧ ∃ V ∈ basics Z, ∀ x ∈ V, ∀ p : Fin n → Z,
        (∀ i, p i ∈ (t i).val) → ∃ w ∈ q.region,
          (∀ i, ∀ y ∈ cyl (c i), ∀ u, seen w y u ↔ p i ∈ u.val) ∧
          ∀ y u, seen w (rekey d y) u ↔ seen x y u := by
  obtain ⟨n,c,t,hn,hc,cov,mesh,rows⟩ := fine_table b a hb r ne q pos
  obtain ⟨d,hd,fin,emb,rg,ns,_⟩ := table_map b a hb ha c
  have eq := (rekey_range d).symm.trans rg
  obtain ⟨ht,V,hv,ok⟩ := install_positive eq fin q hq t rows
  refine ⟨n,c,d,t,hn,hc,cov,mesh,emb,rg,ns,ht,V,hv,?_⟩
  intro x hx p hp
  obtain ⟨w,pin,trans,read⟩ := install hc hd eq x p
  exact ⟨w,ok x hx p hp w pin trans,read⟩
end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
