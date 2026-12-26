import InfinitaryCombinatorics.Constructible.MorassTwoCoordinates

/-! # Internal rows as a small diagram

This model-independent construction uses the ordinal coordinates of the
preceding file. The arrow graphs have exactly the domains in the table.
All choices off their domains disappear when passing to restrictions.
-/

noncomputable section
namespace InfinitaryCombinatorics.Constructible
open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Morass
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.MorassTwo
open InfinitaryCombinatorics.MorassTwo

universe u v
variable {M : Structure.{v}} {D : M.Domain}
variable {E : Coordinates M} {H θ : E.Axis.{u}}

/-- The two primitive conditions on a lower table. -/
structure RowDomain (E : Coordinates M) (D : M.Domain) (H θ : E.Axis.{u}) : Prop where
  stage : Stage E.zf D (E.val H)
  bound : ∀ (i : H.ToType) x, Label_d D (E.point i) x → M.mem x (E.val θ)

namespace RowDomain
variable (R : RowDomain E D H θ)
variable {i j k : H.ToType} {x y : θ.ToType} {g t r : M.Domain}
variable {f l m : θ.ToType → θ.ToType}

def labels (_ : RowDomain E D H θ) (i : H.ToType) : Set θ.ToType :=
  {x | Label_d D (E.point i) (E.point x)}

def values (i : H.ToType) (g : M.Domain) (f : θ.ToType → θ.ToType) : Prop :=
  ∀ x ∈ R.labels i, Rd_entry_d (E.point x) (E.point (f x)) g

def family (i j : H.ToType) : Set (θ.ToType → θ.ToType) :=
  {f | ∃ g, Leg_d D (E.point i) (E.point j) g ∧ R.values i g f}

theorem decode (p : Leg_d D (E.point i) (E.point j) g) : ∃ f, R.values i g f := by
  have total (x : θ.ToType) : ∃ y : θ.ToType, x ∈ R.labels i →
      Rd_entry_d (E.point x) (E.point y) g := by
    by_cases h : x ∈ R.labels i
    · obtain ⟨v,e⟩ := R.stage.get (E.point_mem j) p h
      obtain ⟨y,rfl⟩ := E.points (R.bound j v (R.stage.bounds (E.point_mem j) p e).2)
      exact ⟨y,fun _ => e⟩
    exact ⟨x,fun a => (h a).elim⟩
  choose f hf using total
  exact ⟨f,hf⟩

theorem value (p : Leg_d D (E.point i) (E.point j) g) (d : R.values i g f)
    (e : Rd_entry_d (E.point x) (E.point y) g) : f x = y :=
  E.point_inj (R.stage.value (E.point_mem j) p
    (d _ (R.stage.bounds (E.point_mem j) p e).1) e)

theorem maps (p : Leg_d D (E.point i) (E.point j) g) (d : R.values i g f) :
    MapsTo f (R.labels i) (R.labels j) :=
  fun _ h => (R.stage.bounds (E.point_mem j) p (d _ h)).2

theorem product (p : Leg_d D (E.point i) (E.point j) g) (d : R.values i g f)
    (s : R.values j t l) (q : Leg_d D (E.point i) (E.point k) r) (e : R.values i r m)
    (v : Product_d g t r) : EqOn m (l ∘ f) (R.labels i) :=
  fun _ h => R.value q e (v _ _ _ (d _ h) (s _ (R.maps p d h)))

theorem step (a : LastBefore i j) :
    ∃ s ∈ R.family i j, (∀ x ∈ R.labels i, s x = x ∨ s x ∉ R.labels i) ∧
      ∀ f ∈ R.family i j, EqOn f id (R.labels i) ∨ EqOn f s (R.labels i) := by
  have ih := E.point_mem i
  have jh := E.point_mem j
  obtain ⟨_,_,ci⟩ := R.stage.cell ih
  obtain ⟨_,_,cj⟩ := R.stage.cell jh
  obtain ⟨_,g,_,fix,h,⟨_,d,pre,_,jump,out⟩,all⟩ :=
    (R.stage.row jh cj).fork (E.last.mpr a) ci
  have p : Leg_d D (E.point i) (E.point j) g := ⟨E.point_lt.mpr a.1,_,_,cj,h⟩
  obtain ⟨s,u⟩ := R.decode p
  refine ⟨s,⟨g,p,u⟩,?_,?_⟩
  · intro x hx
    apply or_iff_not_imp_right.mpr
    intro n
    have h' : s x ∈ R.labels i := Classical.byContradiction n
    have below := (R.stage.arrow jh ci cj p).below_cut E.zf (R.stage.row ih ci).1 d
      jump out (u x hx) (R.stage.point ih ci h')
    exact R.value p u (pre _ below)
  rintro f ⟨t,q,z⟩
  rcases all _ (R.stage.entry jh cj q) with rfl|rfl
  · exact .inl fun _ hx => R.value q z (fix _ (R.stage.point ih ci hx))
  exact .inr fun _ hx => R.value q z (u _ hx)

theorem joint (ik : i < k) (lim : ¬ ∃ j, LastBefore j k)
    (hf : f ∈ R.family i k) (hl : l ∈ R.family i k) :
    ∃ j, i < j ∧ j < k ∧ ∃ h ∈ R.family j k, ∃ p ∈ R.family i j, ∃ q ∈ R.family i j,
      EqOn f (h ∘ p) (R.labels i) ∧ EqOn l (h ∘ q) (R.labels i) := by
  obtain ⟨g,b,z⟩ := hf
  obtain ⟨t,c,w⟩ := hl
  have kh := E.point_mem k
  obtain ⟨_,_,ck⟩ := R.stage.cell kh
  obtain ⟨u,uk,iu,_,_,h,p,q,cu,a,x,y,d,e⟩ :=
    (R.stage.row kh ck).directed (E.point_limit ik lim) (E.point_lt.mpr ik)
      (R.stage.entry kh ck b) (R.stage.entry kh ck c)
  obtain ⟨j,jk,rfl⟩ := E.below uk
  have r : Leg_d D (E.point j) (E.point k) h := ⟨uk,_,_,ck,a⟩
  have s : Leg_d D (E.point i) (E.point j) p := ⟨iu,_,_,cu,x⟩
  have v : Leg_d D (E.point i) (E.point j) q := ⟨iu,_,_,cu,y⟩
  obtain ⟨H,u⟩ := R.decode r
  obtain ⟨P,n⟩ := R.decode s
  obtain ⟨Q,o⟩ := R.decode v
  exact ⟨j,E.point_lt.mp iu,jk,H,⟨h,r,u⟩,P,⟨p,s,n⟩,Q,⟨q,v,o⟩,
    R.product s n u b z d,R.product v o u c w e⟩

def diagram : MorassDiagram H.ToType θ.ToType where
  L := R.labels
  F := R.family
  maps := by
    rintro i j f ⟨_,p,d⟩
    exact R.maps p d
  strict := by
    rintro i j f ⟨_,p,d⟩ x hx y hy xy
    exact E.point_lt.mp ((R.stage.strict (E.point_mem j) p (d _ hx) (d _ hy)).mp
      (E.point_lt.mpr xy))
  compose := by
    rintro i j k f g _ _ ⟨_,p,d⟩ ⟨_,q,e⟩
    obtain ⟨_,m,v⟩ := R.stage.compose (E.point_mem k) p q
    obtain ⟨_,s⟩ := R.decode (i := i) (j := k) m
    exact ⟨_,⟨_,m,s⟩,R.product p d e m s v⟩
  factor := by
    rintro i j k h ij jk ⟨_,r,e⟩
    obtain ⟨_,_,p,q,v⟩ := R.stage.factor (E.point_mem k) (E.point_lt.mpr ij) (E.point_lt.mpr jk) r
    obtain ⟨_,d⟩ := R.decode (i := i) (j := j) p
    obtain ⟨_,s⟩ := R.decode (i := j) (j := k) q
    exact ⟨_,⟨_,p,d⟩,_,⟨_,q,s⟩,R.product p d s r e v⟩
  successor := fun h => R.step h
  directed := fun a b p q => R.joint a b p q
  cover := by
    intro i j y ij hy
    have jh := E.point_mem j
    obtain ⟨_,_,cj⟩ := R.stage.cell jh
    obtain ⟨_,kj,g,x,h,e⟩ := (R.stage.row jh cj).cover (E.point_lt.mpr ij)
      (R.stage.point jh cj hy)
    obtain ⟨k,l,rfl⟩ := E.below kj
    have p : Leg_d D (E.point k) (E.point j) g := ⟨kj,_,_,cj,h⟩
    have m := (R.stage.bounds jh p e).1
    obtain ⟨v,rfl⟩ := E.points (R.bound k x m)
    obtain ⟨f,t⟩ := R.decode p
    exact ⟨k,l,f,⟨g,p,t⟩,v,m,R.value p t e⟩

end RowDomain
end InfinitaryCombinatorics.Constructible
