import Formalizations.UniversalNull.StoneNames

/-! A complete embedding pulls back residual readings along an open map of Stone spaces. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open MeasureTheory Filter Set SamplerState
open scoped ENNReal

variable {M W : Type*} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra W]
  (g : BoundedLatticeHom M W) (π : W → M) (adj : GaloisConnection π g)

def stonePull (x : Point W) : Point M := x.comp g

theorem continuous_pull : Continuous (stonePull g) := by
  apply continuous_def.mpr
  intro U op x hx
  obtain ⟨a,ha,sub⟩ := op _ hx
  exact ⟨g a,ha,fun y hy => sub (show stonePull g y a from hy)⟩

include adj in
theorem trace_image (b : W) : stonePull g '' traceSet b = traceSet (π b) := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (trace_le _ _).mpr (adj.le_u_l b) hy
  intro h
  obtain ⟨y,hy⟩ := extend_demands (fun a : M => g a ⊓ b) (fun a => x a)
    ⟨⊤,by simp⟩ (by
      intro a e
      have le : π b ≤ aᶜ := (adj _ _).mpr (by
        rw [map_compl',← disjoint_compl_right_iff,compl_compl,disjoint_iff,inf_comm,e])
      have no : x aᶜ := (trace_le _ _).mpr le h
      rw [map_compl'] at no
      exact propext ⟨no,False.elim⟩)
    (fun a c => ⟨a ⊓ c,by rw [InfHomClass.map_inf,inf_inf_inf_comm,inf_idem],by simp⟩)
  have lo (a) : x a ≤ y (g a) := by
    have z := hy a
    rw [InfHomClass.map_inf] at z
    exact z.trans inf_le_left
  refine ⟨y,?_,?_⟩
  · have z := hy ⊤
    simpa [traceSet] using z
  ext a
  change y (g a) ↔ x a
  have z := lo aᶜ
  rw [map_compl' x,map_compl' g,map_compl' y] at z
  exact ⟨fun h => Classical.byContradiction fun no => z no h,lo a⟩

include adj in
theorem open_pull : IsOpenMap (stonePull g) := by
  intro U op x hx
  obtain ⟨y,hy,rfl⟩ := hx
  obtain ⟨b,hb,sub⟩ := op y hy
  refine ⟨π b,?_,?_⟩
  · rw [← trace_image g π adj]
    exact mem_image_of_mem _ hb
  rw [← trace_image g π adj]
  exact image_mono sub

include adj in
theorem residual_pull : Tendsto (stonePull g) (residual (Point W)) (residual (Point M)) :=
  tendsto_residual_of_isOpenMap (continuous_pull g) (open_pull g π adj)

include adj in
theorem readable_pull {p : Point M → ℝ≥0∞} (read : Readable p) :
    Readable (fun x => p (stonePull g x)) := by
  obtain ⟨f,m,e⟩ := read
  exact ⟨f ∘ stonePull g,m.comp (continuous_pull g).measurable,(residual_pull g π adj).eventually e⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
