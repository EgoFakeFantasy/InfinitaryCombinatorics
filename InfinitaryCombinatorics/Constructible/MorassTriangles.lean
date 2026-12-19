import InfinitaryCombinatorics.Constructible.MorassForks

/-! # Composition, directedness and coverage

The same internal arrows are used in both directions. Function values
away from a source level never enter these statements.
-/

noncomputable section
namespace InfinitaryCombinatorics.Constructible
open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Morass
open InfinitaryCombinatorics.Jensen.Square

universe u v
variable {M : Structure.{v}} {H θ : Ordinal.{u}} {D : M.Domain}
variable {E : Ordinals.{u,v} M}

namespace Chart
variable (C : Chart E D H θ)
variable {i j k : H.ToType} {x y z : θ.ToType} {g t r : M.Domain}
variable {f l m : θ.ToType → θ.ToType}

def Triangle (i j k : H.ToType) : Prop :=
  (∀ f ∈ C.F i j, ∀ l ∈ C.F j k, ∃ m ∈ C.F i k, EqOn m (l ∘ f) (C.L i)) ∧
  (∀ m ∈ C.F i k, ∃ f ∈ C.F i j, ∃ l ∈ C.F j k, EqOn m (l ∘ f) (C.L i))

theorem triangle_iff (ij : i < j) (jk : j < k) :
    Triangle_d (E.point i) (E.point j) (C.incoming j) (C.incoming k) ↔ C.Triangle i j k := by
  constructor
  · intro h
    constructor
    · rintro f ⟨g,a,p⟩ l ⟨t,b,q⟩
      obtain ⟨r,u,c⟩ := h.1 _ _ a.2 b.2
      have d : C.Member i k r := ⟨ij.trans jk,u⟩
      obtain ⟨m,s⟩ := C.decode d
      exact ⟨m,⟨_,d,s⟩,(C.product_iff a b d p q s).mp c⟩
    rintro m ⟨r,d,s⟩
    obtain ⟨g,t,u,v,c⟩ := h.2 _ d.2
    have a : C.Member i j g := ⟨ij,u⟩
    have b : C.Member j k t := ⟨jk,v⟩
    obtain ⟨f,p⟩ := C.decode a
    obtain ⟨l,q⟩ := C.decode b
    exact ⟨f,⟨_,a,p⟩,l,⟨_,b,q⟩,(C.product_iff a b d p q s).mp c⟩
  intro h
  constructor
  · intro g t u v
    have a : C.Member i j g := ⟨ij,u⟩
    have b : C.Member j k t := ⟨jk,v⟩
    obtain ⟨f,p⟩ := C.decode a
    obtain ⟨l,q⟩ := C.decode b
    obtain ⟨m,⟨r,d,s⟩,e⟩ := h.1 f ⟨_,a,p⟩ l ⟨_,b,q⟩
    exact ⟨r,d.2,(C.product_iff a b d p q s).mpr e⟩
  intro r u
  have d : C.Member i k r := ⟨ij.trans jk,u⟩
  obtain ⟨m,s⟩ := C.decode d
  obtain ⟨f,⟨g,a,p⟩,l,⟨t,b,q⟩,e⟩ := h.2 m ⟨_,d,s⟩
  exact ⟨g,t,a.2,b.2,(C.product_iff a b d p q s).mpr e⟩

def Joint (i k : H.ToType) (f l : θ.ToType → θ.ToType) : Prop :=
  ∃ j, i < j ∧ j < k ∧ ∃ m ∈ C.F j k, ∃ a ∈ C.F i j, ∃ b ∈ C.F i j,
    EqOn f (m ∘ a) (C.L i) ∧ EqOn l (m ∘ b) (C.L i)

theorem joint_iff (a : C.Member i k g) (b : C.Member i k t)
    (p : C.Rep i g f) (q : C.Rep i t l) :
    Join_d D (E.point i) (E.point k) (C.incoming k) g t ↔ C.Joint i k f l := by
  constructor
  · rintro ⟨j,jk,ij,_,_,r,u,v,c,d,e,h,s,z⟩
    obtain ⟨y,yk,rfl⟩ := E.below jk
    obtain ⟨rfl,rfl⟩ := C.table.eq (E.point_mem y) c (C.cell y)
    have dr : C.Member y k r := ⟨yk,d⟩
    have eu : C.Member i y u := ⟨E.point_lt.mp ij,e⟩
    have hv : C.Member i y v := ⟨E.point_lt.mp ij,h⟩
    obtain ⟨m,xm⟩ := C.decode dr
    obtain ⟨m₁,xu⟩ := C.decode eu
    obtain ⟨m₂,xv⟩ := C.decode hv
    exact ⟨y,eu.1,yk,m,⟨_,dr,xm⟩,m₁,⟨_,eu,xu⟩,m₂,⟨_,hv,xv⟩,
      (C.product_iff eu dr a xu xm p).mp s,(C.product_iff hv dr b xv xm q).mp z⟩
  rintro ⟨j,ij,jk,m,⟨r,dr,xm⟩,m₁,⟨u,eu,xu⟩,m₂,⟨v,hv,xv⟩,s,z⟩
  exact ⟨E.point j,E.point_lt.mpr jk,E.point_lt.mpr ij,_,_,r,u,v,C.cell j,dr.2,eu.2,hv.2,
    (C.product_iff eu dr a xu xm p).mpr s,(C.product_iff hv dr b xv xm q).mpr z⟩

def Covered (j : H.ToType) : Prop :=
  ∀ y ∈ C.L j, ∃ k, k < j ∧ ∃ f ∈ C.F k j, ∃ x ∈ C.L k, f x = y

theorem covered_iff :
    (∀ y, M.mem y (C.width j) → ∃ k, M.mem k (E.point j) ∧ ∃ g x,
      Rd_entry_d k g (C.incoming j) ∧ Rd_entry_d x y g) ↔ C.Covered j := by
  constructor
  · intro h y hy
    obtain ⟨_,a,g,x,b,c⟩ := h _ hy
    obtain ⟨k,kj,rfl⟩ := E.below a
    have mg : C.Member k j g := ⟨kj,b⟩
    obtain ⟨f,p⟩ := C.decode mg
    obtain ⟨z,hz,rfl⟩ := C.labels ((C.fn mg).bound_l c).1
    exact ⟨k,kj,f,⟨_,mg,p⟩,z,hz,C.value mg p c⟩
  intro h y hy
  obtain ⟨z,hz,rfl⟩ := C.labels hy
  obtain ⟨k,kj,f,⟨g,a,p⟩,x,hx,rfl⟩ := h z hz
  exact ⟨_,E.point_lt.mpr kj,g,_,a.2,p x hx⟩

end Chart

end InfinitaryCombinatorics.Constructible
