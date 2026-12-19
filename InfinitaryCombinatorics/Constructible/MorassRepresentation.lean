import InfinitaryCombinatorics.Constructible.MorassModel

/-! # Equivalence with represented native morass diagrams

One code in the model has to represent the entire family of levels
and maps. Native functions need agree only on their source.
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

variable {N : MorassDiagram H.ToType θ.ToType}

theorem extend (mf : f ∈ C.F i j) (e : EqOn l f (C.L i)) : l ∈ C.F i j := by
  obtain ⟨g,a,p⟩ := mf
  exact ⟨g,a,fun x hx => by rw [e hx]; exact p x hx⟩

structure Presents (N : MorassDiagram H.ToType θ.ToType) : Prop where
  levels : ∀ i, C.L i = N.L i
  arrows : ∀ i j, i < j → ∀ f, f ∈ C.F i j ↔ ∃ g ∈ N.F i j, EqOn f g (N.L i)
  inhabited : ∀ i, (N.L i).Nonempty
  root : ∀ i, (¬ ∃ j, j < i) → ∃ x, N.L i = {x}
  fork : ∀ i j, LastBefore i j →
    (∃ f ∈ N.F i j, EqOn f id (N.L i)) ∧
      ∃ s ∈ N.F i j, ∃ d ∈ N.L i, EqOn s id (Iio d) ∧ s d ∉ N.L i

theorem presents (h : C.Laws) : C.Presents (C.native h) := by
  refine ⟨fun _ => rfl,?_,h.inhabited,h.root,?_⟩
  · intro i j _ f
    exact ⟨fun m => ⟨f,m,fun _ _ => rfl⟩,fun ⟨_,m,e⟩ => C.extend m e⟩
  intro i j a
  obtain ⟨m,s,t,b,_⟩ := h.split a
  exact ⟨m,s,t,b⟩

namespace Presents
variable {C}

theorem get (p : C.Presents N) (m : f ∈ C.F i j) :
    ∃ g ∈ N.F i j, EqOn f g (N.L i) := by
  obtain ⟨_,a,_⟩ := show f ∈ C.F i j from m
  exact (p.arrows _ _ a.1 _).mp m

theorem put (p : C.Presents N) (ij : i < j) (m : f ∈ N.F i j) : f ∈ C.F i j :=
  (p.arrows _ _ ij _).mpr ⟨_,m,fun _ _ => rfl⟩

theorem split (p : C.Presents N) (a : LastBefore i j) : C.Split i j := by
  obtain ⟨⟨f,m,e⟩,s,ms,d,hd,t,out⟩ := p.fork _ _ a
  obtain ⟨g,_,_,all⟩ := N.successor a
  have sg : EqOn s g (N.L i) := (all _ ms).resolve_left fun si =>
    out (by rw [si hd]; exact hd)
  unfold Split
  rw [p.levels i]
  refine ⟨⟨f,p.put a.1 m,e⟩,s,p.put a.1 ms,⟨d,hd,t,out⟩,?_⟩
  intro l ml
  obtain ⟨v,mv,r⟩ := p.get ml
  exact (all _ mv).imp (fun b => r.trans b) fun b => (r.trans b).trans sg.symm

theorem laws (p : C.Presents N) : C.Laws := by
  constructor
  · exact fun i => (p.levels i).symm ▸ p.inhabited i
  · exact fun i hi => (p.levels i).symm ▸ p.root _ hi
  · intro i j f mf
    obtain ⟨g,mg,e⟩ := p.get mf
    rw [p.levels i]
    intro x hx y hy xy
    rw [e hx,e hy]
    exact N.strict mg hx hy xy
  · intro i j k ij jk
    unfold Triangle
    rw [p.levels i]
    constructor
    · intro f mf l ml
      obtain ⟨a,ma,r⟩ := p.get mf
      obtain ⟨b,mb,s⟩ := p.get ml
      obtain ⟨m,mm,e⟩ := N.compose ij jk ma mb
      refine ⟨m,p.put (ij.trans jk) mm,?_⟩
      intro x hx
      rw [e hx,Function.comp_apply,Function.comp_apply,r hx,s (N.maps ma hx)]
    intro m mm
    obtain ⟨g,mg,r⟩ := p.get mm
    obtain ⟨f,mf,l,ml,e⟩ := N.factor ij jk mg
    exact ⟨f,p.put ij mf,l,p.put jk ml,r.trans e⟩
  · exact fun {_ _} a => p.split a
  · intro i k f l ik h mf ml
    obtain ⟨a,ma,r⟩ := p.get mf
    obtain ⟨b,mb,s⟩ := p.get ml
    obtain ⟨j,ij,jk,g,mg,u,mu,v,mv,e,d⟩ := N.directed ik h ma mb
    unfold Joint
    rw [p.levels i]
    exact ⟨j,ij,jk,g,p.put jk mg,u,p.put ij mu,v,p.put ij mv,r.trans e,s.trans d⟩
  intro i j ij y hy
  obtain ⟨k,kj,f,mf,x,hx,e⟩ := N.cover ij (show y ∈ N.L j from p.levels j ▸ hy)
  exact ⟨k,kj,f,p.put kj mf,x,(p.levels k).symm ▸ hx,e⟩

end Presents

theorem native_iff : Diagram_d D (E.val H) ↔
    ∃ N : MorassDiagram H.ToType θ.ToType, C.Presents N :=
  C.diagram_iff.trans ⟨fun h => ⟨_,C.presents h⟩,fun ⟨_,p⟩ => p.laws⟩

end Chart

def NativeMorass (E : Ordinals.{u,v} M) (α θ : Ordinal.{u}) : Prop :=
  ∃ N : MorassDiagram (Order.succ α).ToType θ.ToType,
    ∃ D, ∃ C : Chart E D (Order.succ α) θ, C.Presents N ∧ C.Dimensions

theorem native_iff_realized {α : Ordinal.{u}} :
    NativeMorass E α θ ↔ Realized E α θ := by
  constructor
  · rintro ⟨_,D,C,p,d⟩
    exact ⟨D,C,p.laws,d⟩
  rintro ⟨D,C,h,d⟩
  exact ⟨_,D,C,C.presents h,d⟩

namespace Universe

theorem native_morass_in_L_iff :
    V.{u}.SatisfiesSentence (Thinning.inL Morass.statement) ↔
    ∀ α θ : Ordinal.{u}, RegularInL α → SuccessorInL α θ → NativeMorass inner α θ := by
  rw [morass_statement_in_L_iff]
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => native_iff_realized.symm

end Universe

end InfinitaryCombinatorics.Constructible
