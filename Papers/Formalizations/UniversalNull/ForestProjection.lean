import Formalizations.UniversalNull.PreorderForest
import Formalizations.UniversalNull.RelativeFixedProduct

/-! The specified sampling column and its projection, directly on completions. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open Set MeasureTheory SamplerState InfinitaryCombinatorics.Forcing
open scoped InfinitaryCombinatorics.Forcing

theorem fixed_column {A B G : Type*} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]
    [Group G] (act : G → B ≃o B) (unit : ∀ y, act 1 y = y)
    (mul : ∀ g h y, act g (act h y) = act (g*h) y)
    (f : A ↪o B) (sup : ∀ s, f (sSup s) = sSup (f '' s))
    (ran : ∀ x, x ∈ range f ↔ ∀ g, act g x = x) :
    ∃ i : CompleteLatticeHom A B, (∀ a, i a = f a) ∧
      ∃ proj : B → A, GaloisConnection proj i ∧ ∀ x, (⨆ g, act g x) = i (proj x) := by
  have fix (g : G) (a) := (ran _).mp (mem_range_self (f := f) a) g
  have inf (s : Set A) : f (sInf s) = sInf (f '' s) := by
    have mem : sInf (f '' s) ∈ range f := by
      apply (ran _).mpr
      intro g
      rw [map_sInf,image_image]
      exact congrArg sInf (image_congr fun a _ => fix g a)
    obtain ⟨b,hb⟩ := mem
    apply le_antisymm
    · apply le_sInf
      rintro _ ⟨a,ha,rfl⟩
      exact f.monotone (sInf_le ha)
    rw [← hb]
    apply f.monotone
    apply le_sInf
    intro a ha
    apply f.le_iff_le.mp
    rw [hb]
    exact sInf_le (mem_image_of_mem f ha)
  let i : CompleteLatticeHom A B := { toFun := f, map_sSup' := sup, map_sInf' := inf }
  have h (x : B) : (⨆ g, act g x) ∈ range f := by
    apply (ran _).mpr
    intro g
    rw [map_iSup]
    simp_rw [mul]
    exact (Equiv.mulLeft g).surjective.iSup_comp (fun k => act k x)
  choose proj eq using h
  refine ⟨i,fun _ => rfl,proj,fun x y => ?_,fun x => (eq x).symm⟩
  change proj x ≤ y ↔ x ≤ f y
  rw [← f.le_iff_le,eq]
  exact ⟨fun h => (unit x).ge.trans ((le_iSup (fun g => act g x) 1).trans h),
    fun h => iSup_le fun g => ((act g).monotone h).trans_eq (fix g y)⟩

variable {Z ι : Type*} [TopologicalSpace Z] [Fintype ι]
    (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})


theorem diag_unit (p : Full b a Z ι) : diagonalIso b a hb ha 1 p = p := by
  obtain ⟨s,hs,rfl⟩ := event_rep _ p
  apply Subtype.ext
  apply Filter.Germ.coe_eq.mpr
  apply Filter.Eventually.of_forall
  intro w
  change (diag 1 w ∈ s) = (w ∈ s)
  simp [diag]

theorem diag_mul (g h : Move) (p : Full b a Z ι) :
    diagonalIso b a hb ha g⁻¹ (diagonalIso b a hb ha h⁻¹ p) =
      diagonalIso b a hb ha (g*h)⁻¹ p := by
  obtain ⟨s,hs,rfl⟩ := event_rep _ p
  apply Subtype.ext
  apply Filter.Germ.coe_eq.mpr
  apply Filter.Eventually.of_forall
  intro w
  change (diag h⁻¹ (diag g⁻¹ w) ∈ s) = (diag (g*h)⁻¹ w ∈ s)
  simp [diag,mul_smul]

variable {P : Type*} [Preorder P] [Nonempty P]

theorem forest_column :
    ∃ e : Completion (Step (SpaceOf P) (inputs b a ι)) ≃o Full b a (SpaceOf P) ι,
    ∃ i : CompleteLatticeHom (Completion (ι → P)) (Completion (Step (SpaceOf P) (inputs b a ι))),
    ∃ proj, Function.Injective i ∧ GaloisConnection proj i ∧
      (∀ p, e (cone p) = p.value) ∧ (∀ t, e (i (cone t)) = sampleVal b a (conditionRows t).val) ∧
      (∀ x, x ∈ range i ↔ fixedEvent b a hb ha (e x)) ∧
      ∀ x, (⨆ g : Move, e.symm (diagonalIso b a hb ha g⁻¹ (e x))) = i (proj x) := by
  obtain ⟨e,f,hp,ht,s,r⟩ := forcing_fixed_preorder (P := P) (ι := ι) b a hb ha
  let act := fun g : Move => (e.trans (diagonalIso b a hb ha g⁻¹)).trans e.symm
  have eval (g x) : act g x = e.symm (diagonalIso b a hb ha g⁻¹ (e x)) := rfl
  obtain ⟨i,hi,proj,adj,orb⟩ := fixed_column act
    (fun x => by rw [eval,inv_one,diag_unit,e.symm_apply_apply])
    (fun g h x => by rw [eval,eval,eval,e.apply_symm_apply,diag_mul]) f s (by
      intro x
      rw [r]
      constructor
      · intro h g
        rw [eval,e.symm_apply_eq]
        exact h _
      intro h g
      have l := h g⁻¹
      rw [eval,e.symm_apply_eq,inv_inv] at l
      exact l)
  have eq : ⇑i = ⇑f := funext hi
  exact ⟨e,i,proj,eq.symm ▸ f.injective,adj,hp,fun t => by rw [hi,ht],by rw [eq]; exact r,orb⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
