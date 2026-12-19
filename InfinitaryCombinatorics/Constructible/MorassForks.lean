import InfinitaryCombinatorics.Constructible.MorassCharts

/-! # Successor steps on both sides of the coding

Equality on the source determines the exact internal graph. The cut
and the image outside the old level are preserved in both directions.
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

theorem rep_eq (a : C.Member i j g) (b : C.Member i j t) (p : C.Rep i g f)
    (q : C.Rep i t l) (e : EqOn f l (C.L i)) : g = t := by
  apply E.zf.1.eq_of_same_members
  have sub {r s : M.Domain} {u v : θ.ToType → θ.ToType} (mr : C.Member i j r)
      (pr : C.Rep i r u) (ps : C.Rep i s v) (eq : EqOn u v (C.L i)) : M.MemberSubset r s := by
    apply relation_subset E.zf (fn0_function_l (ZF.modelsKP E.zf) (C.fn mr)).1.1
    intro x y xy
    obtain ⟨z,hz,rfl,rfl⟩ := C.pair mr pr xy
    rw [eq hz]
    exact ps _ hz
  exact fun x => ⟨sub a p q e x,sub b q p e.symm x⟩

theorem fixed_iff (a : C.Member i j g) (p : C.Rep i g f) :
    Fixed_d (C.width i) g ↔ EqOn f id (C.L i) := by
  refine ⟨fun h x hx => C.value a p (h _ hx),?_⟩
  intro e x hx
  obtain ⟨z,hz,rfl⟩ := C.labels hx
  have a' := p _ hz
  rw [show f z = z from e hz] at a'
  exact a'

def Split (i j : H.ToType) : Prop :=
  (∃ f ∈ C.F i j, EqOn f id (C.L i)) ∧
    ∃ s ∈ C.F i j, (∃ d ∈ C.L i, EqOn s id (Iio d) ∧ s d ∉ C.L i) ∧
      ∀ g ∈ C.F i j, EqOn g id (C.L i) ∨ EqOn g s (C.L i)

theorem split_iff (ij : i < j) : Fork_d (E.point i) (C.width i) (C.incoming j) ↔
    C.Split i j := by
  constructor
  · rintro ⟨g,t,a,b,c,⟨d,du,fix,_,e,out⟩,all⟩
    have mg : C.Member i j g := ⟨ij,a⟩
    have mt : C.Member i j t := ⟨ij,c⟩
    obtain ⟨f,p⟩ := C.decode mg
    obtain ⟨l,q⟩ := C.decode mt
    obtain ⟨x,hx,rfl⟩ := C.labels du
    obtain rfl := Transitions.value_unique (C.fn mt) e (q _ hx)
    refine ⟨⟨f,⟨_,mg,p⟩,(C.fixed_iff mg p).mp b⟩,l,⟨_,mt,q⟩,
      ⟨x,hx,fun _ h => C.value mt q (fix _ (E.point_lt.mpr h)),out⟩,?_⟩
    rintro m ⟨r,mr,u⟩
    rcases all r mr.2 with rfl|rfl
    · exact .inl ((C.fixed_iff mr u).mp b)
    exact .inr fun z hz => C.value mr u (q _ hz)
  rintro ⟨⟨f,⟨g,mg,p⟩,fix⟩,l,⟨t,mt,q⟩,⟨d,hd,e,out⟩,all⟩
  refine ⟨g,t,mg.2,(C.fixed_iff mg p).mpr fix,mt.2,⟨E.point d,hd,?_,_,q _ hd,out⟩,?_⟩
  · intro x h
    obtain ⟨z,hz,rfl⟩ := E.below h
    have r := q z (C.lower _ hz.le hd)
    rw [show l z = z from e hz] at r
    exact r
  intro r hr
  have mr : C.Member i j r := ⟨ij,hr⟩
  obtain ⟨m,u⟩ := C.decode mr
  rcases all m ⟨_,mr,u⟩ with a|a
  · exact .inl (C.rep_eq mr mg u p (a.trans fix.symm))
  exact .inr (C.rep_eq mr mt u q a)

theorem outside (mono : StrictMonoOn f (C.L i))
    (hd : x ∈ C.L i) (fix : EqOn f id (Iio x)) (out : f x ∉ C.L i)
    (hy : y ∈ C.L i) : f y = y ∨ f y ∉ C.L i := by
  rcases lt_or_ge y x with l|l
  · exact .inl (fix l)
  exact .inr fun a => out (C.lower _ (mono.monotoneOn hd hy l) a)

end Chart

end InfinitaryCombinatorics.Constructible
