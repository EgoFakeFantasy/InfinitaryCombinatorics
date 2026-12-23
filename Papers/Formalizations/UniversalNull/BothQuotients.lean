import Formalizations.UniversalNull.ForwardColumn

/-! Two strict quotient names for the very same completed birth amalgam. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.Birth
open Set MeasureTheory Filter SamplerState InfinitaryCombinatorics.Forcing KeyFiltration
open scoped InfinitaryCombinatorics.Forcing ENNReal
universe u

variable {P : Type u} [Preorder P]

theorem singleton_product (P : Type u) [Preorder P] :
    ∃ e : Completion P ≃o Completion (Unit → P), ∀ p, e (cone p) = cone (fun _ => p) := by
  let j (p : P) := cone (fun _ : Unit => p)
  have span : ∀ x, spanned j x := by
    apply span_of_dense
    intro x hx
    obtain ⟨_,⟨p,rfl⟩,le⟩ := cone_dense.2 x hx
    exact ⟨p (),cone_pos _,(cone_mono (show (fun _ : Unit => p ()) ≤ p from
      fun t => by cases t; exact le_rfl)).trans le⟩
  have comp (p q : P) : Disjoint (j p) (j q) ↔ Disjoint (cone p) (cone q) := by
    rw [disjoint_iff,disjoint_iff]
    apply not_iff_not.mp
    change cone (fun _ : Unit => p) ⊓ cone (fun _ : Unit => q) ≠ ⊥ ↔ cone p ⊓ cone q ≠ ⊥
    rw [cone_compat,cone_compat]
    exact ⟨by rintro ⟨z,h,k⟩; exact ⟨z (),h (),k ()⟩,
      by rintro ⟨z,h,k⟩; exact ⟨fun _ => z,fun _ => h,fun _ => k⟩⟩
  obtain ⟨e,eq,_,sur⟩ := fixed_compare cone j (fun _ : Unit => OrderIso.refl _) cone_span
    (fun _ _ => rfl) (fun _ _ => span _) comp
  exact ⟨OrderIso.ofSurjective e (fun x => (sur x).mpr fun _ => rfl),eq⟩

variable [Nonempty P] (b : Measure Bool) [IsProbabilityMeasure b]
    (a : Measure ℕ) [IsProbabilityMeasure a] (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})

abbrev SingleStep (P : Type u) [Preorder P] :=
  Completion (Step (SpaceOf P) (inputs b a Unit))

include hb ha in
theorem forward_name {B : Type u} [CompleteBooleanAlgebra B] [Nontrivial B]
    (e : B ≃o Full b a (SpaceOf P) Unit) (j : CompleteLatticeHom (Completion P) B)
    (samp : ∀ p, e (j (cone p)) = sampleVal b a (fun _ : Unit => stoneLabel (cone p)))
    (f : CompleteLatticeHom (Completion P) (OneColumn (Completion P))) (pr : project f = projection)
    {m : Completion P → ℝ≥0∞} (hp : Charge m) (pos : ∀ t, t ≠ ⊥ → 0 < m t) :
    ∃ v, StrictName (Relative.foot j f) v := by
  let := sectionBA (Z := SpaceOf P) (inputs b a Unit) (rectangle_pos b a hb ha)
  obtain ⟨q,hq,pin,hit⟩ := forward_columns f pr b a hp pos hb ha
  have nz (u : B) (h : u ≠ ⊥) : e u ≠ ⊥ := fun he => h (e.injective (he.trans (map_bot e).symm))
  obtain ⟨i,_⟩ := hit (e ⊤) (nz _ top_ne_bot)
  have ni : Nonempty TableIndex := ⟨i⟩
  let p := fun i x => q i x ∘ e
  have charges (i x) : Charge (p i x) :=
    (hq i x).pull (CompleteLatticeHom.OrderIso.toCompleteLatticeHom e).toBoundedLatticeHom
  have tests (i) : ∀ t ∈ range (cone (P := P)), ∀ x : Point (OneColumn (Completion P)),
      x (f t) → p i x (j t) = 1 := by
    rintro _ ⟨t,rfl⟩ x hx
    change q i x (e (j (cone t))) = 1
    rw [samp]
    exact pin i _ (cone_pos _) x hx
  have dense (x : Completion P) (h : x ≠ ⊥) :
      ∃ d ∈ range (cone (P := P)), d ≠ ⊥ ∧ d ≤ x := by
    obtain ⟨_,⟨t,rfl⟩,l⟩ := cone_dense.2 x h
    exact ⟨_,mem_range_self _,cone_pos t,l⟩
  obtain ⟨R,v,hv,eq⟩ := strict_possible f j _ dense p charges tests (fun x h => hit _ (nz x h))
  obtain ⟨β,_,sat⟩ := pair_orbit f pr
  exact StrictName.orbit f j hv β sat eq


include hb ha in
theorem both_quotients {m : Completion P → ℝ≥0∞} (hp : Charge m)
    (pos : ∀ t, t ≠ ⊥ → 0 < m t) :
    ∃ e : SingleStep b a P ≃o Full b a (SpaceOf P) Unit,
    ∃ j : CompleteLatticeHom (Completion P) (SingleStep b a P),
      Function.Injective j ∧ (∀ p, e (cone p) = p.value) ∧
      (∀ p, e (j (cone p)) = sampleVal b a (fun _ : Unit => stoneLabel (cone p))) ∧
      (∀ x, x ∈ range j ↔ fixedEvent b a hb ha (e x)) ∧
    ∃ f : CompleteLatticeHom (Completion P) (OneColumn (Completion P)),
      Function.Injective f ∧ project f = projection ∧
    ∃ c : Relative.Columns f j, (∀ t, c.left (f t) = c.right (j t)) ∧
      (∃ q, StrictName (project c.right) q) ∧ (∃ q, StrictName (project c.left) q) := by
  let := sectionBA (Z := SpaceOf P) (inputs b a Unit) (rectangle_pos b a hb ha)
  obtain ⟨e,j₀,_,inj,_,val,samp,fix,_⟩ := forest_column (P := P) (ι := Unit) b a hb ha
  obtain ⟨l,hl⟩ := singleton_product P
  let j := j₀.comp (CompleteLatticeHom.OrderIso.toCompleteLatticeHom l)
  have ji : Function.Injective j := inj.comp l.injective
  have sample (p) : e (j (cone p)) = sampleVal b a (fun _ : Unit => stoneLabel (cone p)) := by
    change e (j₀ (l (cone p))) = _
    rw [hl,samp]
    rfl
  have fixed (x) : x ∈ range j ↔ fixedEvent b a hb ha (e x) := by
    rw [← fix]
    exact ⟨by rintro ⟨u,rfl⟩; exact ⟨l u,rfl⟩,
      by rintro ⟨u,rfl⟩; exact ⟨l.symm u,congrArg j₀ (l.apply_symm_apply u)⟩⟩
  obtain ⟨f,fi,pr⟩ := pair_column (SpaceOf P) (Completion P)
  obtain ⟨c⟩ := Relative.columns f j fi ji
  refine ⟨e,j,ji,val,sample,fixed,f,fi,pr,c,c.comm fi,?_,?_⟩
  · let k := (CompleteLatticeHom.OrderIso.toCompleteLatticeHom e).comp j
    obtain ⟨s,α,_,_,support⟩ := birth_support (rectangle_pos b a hb ha) k
    let F : Move → BoundedLatticeHom (OneColumn (Completion P)) (SingleStep b a P) :=
      fun g => (CompleteLatticeHom.OrderIso.toCompleteLatticeHom e.symm).toBoundedLatticeHom.comp
        (s.comp (α g))
    have join (x) : (⨆ g, F g x) = Relative.foot f j x := by
      apply e.injective
      rw [OrderIso.map_iSup,Relative.foot,pr]
      exact (iSup_congr fun g => e.apply_symm_apply (s (α g x))).trans (support x)
    obtain ⟨p,h⟩ := strict_family F _ join
    obtain ⟨q,hq,_,_⟩ := c.pushRight h
    exact ⟨q,hq⟩
  haveI : Nontrivial (SingleStep b a P) := Function.Injective.nontrivial ji
  obtain ⟨p,h⟩ := forward_name b a hb ha e j sample f pr hp pos
  obtain ⟨q,hq,_,_⟩ := c.pushLeft fi h
  exact ⟨q,hq⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.Birth
