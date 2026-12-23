import Formalizations.UniversalNull.BirthForward

/-! Transfer finitely many whole-key decisions through the actual state. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.Birth
open Set MeasureTheory Filter SamplerState InfinitaryCombinatorics.Forcing KeyFiltration
open scoped InfinitaryCombinatorics.Forcing ENNReal

variable {Z ι J : Type*} [TopologicalSpace Z] {ν : Measure Input} {c : ι → Cell}

theorem cyl_open (e : Cell) : IsOpen (cyl e) := by
  have h : Continuous (KeyFiltration.code e.1) :=
    continuous_fst.prodMk (continuous_pi fun i => (continuous_apply i.val).comp continuous_snd)
  exact (isOpen_discrete ({e.2} : Set (ℕ × (Fin e.1 → Bool)))).preimage h

theorem local_decisions {w : World Z} {t : Label Z} {K : Set Input} (hK : IsCompact K)
    (dec : ∀ y, seen w y t ∨ seen w y ⟨t.valᶜ,t.property.compl⟩) :
    ∃ u : OpenPart Z, w ∈ u.val ∧
      ∀ v ∈ u.val, ∀ y ∈ K, seen v y t ↔ seen w y t := by
  let D := {r : Cell // w ∈ mark t r ∨ w ∈ mark ⟨t.valᶜ,t.property.compl⟩ r}
  have cov : K ⊆ ⋃ r : D, cyl r.val := by
    intro y _
    rcases dec y with ⟨d,h,a⟩|⟨d,h,a⟩
    · exact mem_iUnion.mpr ⟨⟨d,Or.inl a⟩,h⟩
    exact mem_iUnion.mpr ⟨⟨d,Or.inr a⟩,h⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover _ (fun _ => cyl_open _) cov
  have chooseTest (r : D) : ∃ U : Set (World Z), IsOpen U ∧ w ∈ U ∧
      ∀ v ∈ U, ∀ y ∈ cyl r.val, seen v y t ↔ seen w y t := by
    rcases r.property with h|h
    · exact ⟨_,mark_open t r.val,h,fun _ k _ hy =>
        iff_of_true ⟨_,hy,k⟩ ⟨_,hy,h⟩⟩
    have no (v : World Z) (a : v ∈ mark ⟨t.valᶜ,t.property.compl⟩ r.val)
        (y) (hy : y ∈ cyl r.val) : ¬ seen v y t := by
      rintro ⟨d,hd,m⟩
      exact a y hy (m y hd)
    exact ⟨_,mark_open ⟨t.valᶜ,t.property.compl⟩ r.val,h,fun v a y b =>
      iff_of_false (no v a y b) (no w h y b)⟩
  choose U op mem const using chooseTest
  refine ⟨⟨⋂ r ∈ s, U r,isOpen_biInter_finset fun i _ => op i⟩,mem_iInter₂.mpr fun i _ => mem i,?_⟩
  intro v hv y hy
  obtain ⟨r,hr,h⟩ := mem_iUnion₂.mp (hs hy)
  exact const r v (mem_iInter₂.mp hv r hr) y h

theorem Installed.pull_open (s : Installed Z ν c) (p : Mounted Z ι)
    (x : World Z) (hx : x ∈ p.1.val) (z : ι → Z) (hz : ∀ i, z i ∈ (p.2.val i).val)
    (u : OpenPart Z) (hw : s.w x z ∈ u.val) :
    ∃ q ≤ p, covers s.w u q := by
  obtain ⟨b,hb,inc⟩ := u.property _ hw
  obtain ⟨v,hv⟩ := transfer_box s.pieces b
  have vx : x ∈ v.region := by
    intro y
    rw [hv,← s.rest x z y]
    exact hb _
  choose n d t cov _ rows using fun i => partition b (c i)
  let a : ι → Label Z := fun i => ⟨(p.2.val i).val ∩ ⋂ j, (t i j).val,
    (p.2.val i).property.inter (isClopen_iInter_of_finite fun j => (t i j).property)⟩
  have ha (i) : z i ∈ (a i).val := by
    refine ⟨hz i,mem_iInter.mpr fun j => ?_⟩
    let y := put (d i j) (fun _ => false)
    have hd : y ∈ cyl (d i j) := put_mem _ _
    have hc : y ∈ cyl (c i) := (cov i) ▸ mem_iUnion.mpr ⟨j,hd⟩
    rw [← rows i j y hd,← s.pin x z i y hc]
    exact hb _
  let q : Mounted Z ι := (⟨p.1.val ∩ v.region,p.1.property.1.inter v.isOpen,x,hx,vx⟩,
    ⟨a,fun i => ⟨z i,ha i⟩⟩)
  refine ⟨q,⟨inter_subset_left,fun _ => inter_subset_left⟩,?_⟩
  intro y hy l hl
  apply inc
  intro w
  by_cases wc : w ∈ support c
  · obtain ⟨i,hi⟩ := mem_iUnion.mp wc
    obtain ⟨j,hj⟩ := mem_iUnion.mp ((cov i).symm ▸ hi : w ∈ ⋃ j, cyl (d i j))
    rw [rows i j w hj,s.pin y l i w hi]
    exact mem_iInter.mp (hl i).2 j
  obtain ⟨r,rfl⟩ := (show w ∈ range (rekey s.d) by rw [rekey_range,s.cover]; exact wc)
  rw [s.rest,← hv]
  exact hy.2 r

variable [CompactSpace Z] [Fintype J]

/-- Locally, the old reading is constant on an open set whose Boolean value
is taken by the installed state. This works for any function of all the
specified labels over the whole compact set of inputs. -/
theorem Installed.decide (s : Installed Z ν c) (t : J → Label Z) {K : Set Input} (hK : IsCompact K)
    (p : Mounted Z ι) :
    ∃ q ≤ p, ∃ u : OpenPart Z, cone q ≤ s.state (old u) ∧ covers s.w u q ∧
      ∀ v ∈ u.val, ∀ v' ∈ u.val, ∀ y ∈ K, ∀ j, seen v y (t j) ↔ seen v' y (t j) := by
  let b : J → Label Z := fun j => ⟨(t j).valᶜ,(t j).property.compl⟩
  have decisions (j : J) := (seen_decides (t j)).and (seen_decides (b j))
  obtain ⟨x,hx,h⟩ := (dense_of_mem_residual (eventually_countable_forall.mpr decisions)).inter_open_nonempty _
    p.1.property.1 p.1.property.2
  choose z hz using p.2.property
  have ok (j : J) (y : Input) : seen (s.w x z) y (t j) ∨ seen (s.w x z) y (b j) := by
    by_cases hy : y ∈ support c
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hy
      rw [s.pin_read x z i _ hi,s.pin_read x z i _ hi]
      exact Classical.em _
    obtain ⟨k,rfl⟩ := (show y ∈ range (rekey s.d) by rw [rekey_range,s.cover]; exact hy)
    rw [s.rest_read,s.rest_read,(h j).1 k,(h j).2 k]
    exact Classical.em _
  choose v mem same using fun j => local_decisions hK (ok j)
  let u : OpenPart Z := ⟨⋂ j, (v j).val,isOpen_iInter_of_finite fun j => (v j).property⟩
  obtain ⟨q,le,hit⟩ := s.pull_open p x hx z hz u (mem_iInter.mpr mem)
  exact ⟨q,le,u,s.realize u q hit,hit,fun r a l d y k j =>
    (same j r (mem_iInter.mp a j) y k).trans (same j l (mem_iInter.mp d j) y k).symm⟩

theorem Installed.test_value {L : Type*} (s : Installed Z ν c) (t : J → Label Z)
    {K : Set Input} (hK : IsCompact K) (F : World Z → L)
    (uses : ∀ v w, (∀ y ∈ K, ∀ j, seen v y (t j) ↔ seen w y (t j)) → F v = F w)
    (p : Mounted Z ι) :
    ∃ q ≤ p, ∃ r : L,
      (∀ x ∈ q.1.val, ∀ z : ι → Z, (∀ i, z i ∈ (q.2.val i).val) → F (s.w x z) = r) ∧
      ∀ S : Set L, ∀ m : MeasurableSet (F ⁻¹' S),
        cone q ≤ s.state (event _ _ m) ↔ r ∈ S := by
  obtain ⟨q,le,u,low,hit,same⟩ := s.decide t hK p
  obtain ⟨x,hx⟩ := q.1.property.2
  choose z hz using q.2.property
  let r := F (s.w x z)
  have eq (v) (hv : v ∈ u.val) : F v = r := uses _ _ (same v hv _ (hit x hx z hz))
  refine ⟨q,le,r,fun y hy d hd => eq _ (hit y hy d hd),fun S m => ?_⟩
  have mono : Monotone s.state := fun _ _ l =>
    inf_eq_left.mp (by rw [← InfHomClass.map_inf,inf_eq_left.mpr l])
  constructor
  · intro h
    by_contra no
    have upper : old u ≤ (event _ _ m)ᶜ := by
      apply (event_le _ (hs := u.property.measurableSet) (ht := m.compl)).mpr
      exact Eventually.of_forall fun v hv hm => no (eq v hv ▸ (show F v ∈ S from hm))
    have a := low.trans (mono upper)
    rw [map_compl'] at a
    exact cone_pos q (bot_unique (disjoint_compl_right h a))
  intro h
  exact low.trans (mono ((event_le _).mpr (Eventually.of_forall fun v hv =>
    (show F v ∈ S from (eq v hv).symm ▸ h))))

variable {G E : Type*}

def pinMass (s : Installed Z ν c) (t : J → Label Z)
    (μ₁ : Measure (G → Input)) (μ₂ : Measure (E → Input))
    (H : Set (E → Input)) (test : (G → J → Prop) → (E → J → Prop) → Prop) (v : World Z) :=
  μ₁.prod μ₂ {y | y.2 ∈ H ∧ test (fun i j => seen v (y.1 i) (t j))
    (fun i j => seen v (rekey s.d (y.2 i)) (t j))}

theorem Installed.forward_mass [Countable G] (s : Installed Z ν c) (t : J → Label Z)
    (μ₁ : Measure (G → Input)) [IsProbabilityMeasure μ₁]
    (μ₂ : Measure (E → Input)) [IsProbabilityMeasure μ₂]
    (f : G → ι) (full : μ₁ (rectangle (c ∘ f)) = 1)
    (H : Set (E → Input)) (test : (G → J → Prop) → (E → J → Prop) → Prop)
    {K : Set Input} (hK : IsCompact K)
    (pins : ∀ i, cyl (c (f i)) ⊆ K) (rest : ∀ y ∈ H, ∀ i, rekey s.d (y i) ∈ K)
    (p : Mounted Z ι) :
    ∃ q ≤ p, ∃ r : ℝ≥0∞,
      (∀ x ∈ q.1.val, ∀ z : ι → Z, (∀ i, z i ∈ (q.2.val i).val) →
        μ₂ {y | y ∈ H ∧ test (fun i j => z (f i) ∈ (t j).val)
          (fun i j => seen x (y i) (t j))} = r) ∧
      ∀ S : Set ℝ≥0∞, ∀ m : MeasurableSet (pinMass s t μ₁ μ₂ H test ⁻¹' S),
        cone q ≤ s.state (event _ _ m) ↔ r ∈ S := by
  have ae : ∀ᵐ z ∂μ₁, z ∈ rectangle (c ∘ f) :=
    mem_ae_iff.mpr ((prob_compl_eq_zero_iff (MeasurableSet.univ_pi fun _ => cyl_measurable _)).mpr full)
  have lift : ∀ᵐ y ∂μ₁.prod μ₂, y.1 ∈ rectangle (c ∘ f) :=
    (Measure.quasiMeasurePreserving_fst (μ := μ₁) (ν := μ₂)).tendsto_ae.eventually ae
  let F := pinMass s t μ₁ μ₂ H test
  have useK (v w) (h : ∀ y ∈ K, ∀ j, seen v y (t j) ↔ seen w y (t j)) : F v = F w := by
    apply measure_congr
    apply eventuallyEqSet_iff.mpr
    filter_upwards [lift] with y hy
    refine and_congr_right fun a => ?_
    have e : (fun i j => seen v (y.1 i) (t j)) = fun i j => seen w (y.1 i) (t j) :=
      funext fun i => funext fun j => propext (h _ (pins i (hy i (mem_univ _))) j)
    have d : (fun i j => seen v (rekey s.d (y.2 i)) (t j)) =
        fun i j => seen w (rekey s.d (y.2 i)) (t j) :=
      funext fun i => funext fun j => propext (h _ (rest _ a i) j)
    rw [e,d]
  obtain ⟨q,le,r,fr,tr⟩ := s.test_value t hK F useK p
  refine ⟨q,le,r,?_,tr⟩
  intro x hx z hz
  let W := {y | y ∈ H ∧ test (fun i j => z (f i) ∈ (t j).val)
    (fun i j => seen x (y i) (t j))}
  have eq : μ₁.prod μ₂ (univ ×ˢ W) = μ₂ W := by rw [Measure.prod_prod,measure_univ,one_mul]
  refine eq.symm.trans (Eq.trans ?_ (fr x hx z hz))
  apply measure_congr
  apply eventuallyEqSet_iff.mpr
  filter_upwards [lift] with y hy
  have e : (fun i j => seen (s.w x z) (y.1 i) (t j)) = fun i j => z (f i) ∈ (t j).val :=
    funext fun i => funext fun j => propext (s.pin_read x z _ _ (hy i (mem_univ _)) _)
  simp only [W,mem_prod,mem_univ,true_and,mem_ofPred_eq,e,s.rest_read]

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.Birth
