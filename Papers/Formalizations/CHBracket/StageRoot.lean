import Formalizations.CHBracket.LiftedCuts
import Formalizations.CHBracket.StageLabels

/-!
# A generic on one level of the filtration

All density tests are sets in the original model. A failed universal
requirement can be excluded uniformly by avoiding its set of bad roots.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

namespace Cuts
variable {w κ : S.Domain}
variable {J i j p q a b c x y : S.Domain}
open Blend
variable {k B R L F D V X Y r s t u v z a' b' p' q' u' x' y' : S.Domain}
variable {M N O E H G A T W U Z₀ m n e f g h₀ l i' j' m' n' s' t' r' v' z' : S.Domain}
open Palette
open Grading
variable {π : Filtration S} {P : Run S π.k} {Δ : Grading π P F E M N}
variable {α β γ δ θ η Y₀ X₀ K H₀ Q₀ D₀ V₀ L₀ U₀ G₀ J₀ n₀ p₀ q₀ r₀ i₀ j₀ : S.Domain}
variable {C P₀ P₁ D₁ T₁ H₁ L₁ H₂ V₁ Y₁ F₁ Z₁ c₀ d₀ a₀ b₀ x₀ y₀ t₀ u₀ l₀ : S.Domain}
namespace ReadingRows
variable {g₀ : Grades π w}
variable {G₀' : S.Domain → Prop}

structure RootFilter (π : Filtration S) (α : S.Domain) (G₀' : S.Domain → Prop) : Prop where
  ak : S.mem α π.k
  has : ∀ a, G₀' a → π.Level α a
  inhabited : ∃ a, G₀' a
  up : ∀ a b, G₀' a → π.Level α b → π.Le a b → G₀' b
  pair : ∀ a b, G₀' a → G₀' b → ∃ c, G₀' c ∧ Subroot π α a c ∧ Subroot π α b c
  meets : ∀ a, G₀' a → ∀ D, (∀ b, Subroot π α a b → ∃ c, Subroot π α b c ∧ S.mem c D) →
    ∃ c, G₀' c ∧ S.mem c D

def Hit (π : Filtration S) (α : S.Domain) (G₀' : S.Domain → Prop) (F n p : S.Domain) :=
  ∃ a, G₀' a ∧ Label π α F n p a

def InTail (π : Filtration S) (α : S.Domain) (G₀' : S.Domain → Prop) (p : S.Domain) :=
  π.Has p ∧ ∃ a, G₀' a ∧ π.Cut α p a

def Below (π : Filtration S) (α : S.Domain) (G₀' : S.Domain → Prop) (p q : S.Domain) :=
  ∃ b r, G₀' b ∧ Over π α q b r ∧ π.Le r p

def Preserved (g₀ : Grades π w) (α : S.Domain) (G₀' : S.Domain → Prop) (i m p q : S.Domain) :=
  ∃ b r, G₀' b ∧ Over π α q b r ∧ π.Le r p ∧ g₀.KeepsAt i m p r

namespace RootFilter
variable (f₀ : RootFilter π α G₀')
include f₀

theorem avoid (h : ∀ a, G₀' a → ¬ S.mem a D) :
    ∃ a, G₀' a ∧ ∀ b, Subroot π α a b → ¬ S.mem b D := by
  have zf' := ZFC.models_zf_l π.z
  let k := π.k
  let B := π.B
  let R := π.R
  let L := π.L
  obtainₛ U,u := ⟪b ∈ B | b ∈ D ∨ ∀ c ∈ D, ¬ stageSubroot_sat_l(k,B,R,L,α,b,c)⟫
  obtain ⟨a,v⟩ := f₀.inhabited
  obtain ⟨x,g,j⟩ := f₀.meets _ v U (by
    intro b l
    by_cases e : ∃ c, S.mem c D ∧ Subroot π α b c
    · obtain ⟨c,m,t⟩ := e
      exact ⟨c,t,(u _).mpr ⟨t.1.1,.inl m⟩⟩
    exact ⟨b,sub_refl π l.1,(u _).mpr ⟨l.1.1,.inr (fun c m d => e ⟨c,m,d⟩)⟩⟩)
  have z := ((u _).mp j).2.resolve_left (h _ g)
  exact ⟨x,g,fun _ d m => z _ m d⟩

theorem hit_tail (h : Hit π α G₀' F n p) : InTail π α G₀' p := by
  obtain ⟨a,g,_,hp,⟨b,_,pb,ab⟩,_⟩ := h
  exact ⟨hp,b,f₀.up _ _ g pb.1 ab,pb⟩

theorem hit_iff (t : InTail π α G₀' p) :
    Hit π α G₀' F n p ↔ ∃ z, KPair_d S z n p ∧ ∃ a, G₀' a ∧ Rd_entry_d z a F := by
  constructor
  · rintro ⟨a,v,_,_,_,z,h,x,_,l,m,u⟩
    exact ⟨z,h,x,f₀.up _ _ v l u,m⟩
  rintro ⟨z,h,a,g,e⟩
  obtain ⟨hp,b,f,pb⟩ := t
  obtain ⟨c,j,ca,cb⟩ := f₀.pair _ _ g f
  exact ⟨c,j,ca.1,hp,⟨b,pb.1.1,pb,cb.2⟩,z,h,a,(f₀.has _ g).1,f₀.has _ g,e,ca.2⟩

end RootFilter

theorem root_filter {T : Lifted S κ w} (g : Generic_d S T.ground.B T.ground.R T.ground.B G₀') :
    RootFilter T.first κ G₀' := by
  have l a (x : G₀' a) := (T.lower _).mp (g.proper _ x).1
  refine ⟨T.move,l,g.inhabited,?_,?_,?_⟩
  · intro a b h m v
    have hb := (T.lower _).mpr m
    exact g.upward _ _ h hb ((T.lower_order (g.proper _ h).1 hb).mpr v)
  · intro a b d e
    obtain ⟨c,k₀,ca,cb⟩ := g.directed _ _ d e
    have hc := (g.proper _ k₀).1
    exact ⟨c,k₀,⟨l _ k₀,(T.lower_order hc (g.proper _ d).1).mp ca⟩,
      l _ k₀,(T.lower_order hc (g.proper _ e).1).mp cb⟩
  intro a h D d
  refine g.meets a h D ?_
  rintro b ⟨hb,_,ba⟩
  obtain ⟨c,o,u⟩ := d _ ⟨(T.lower _).mp hb,(T.lower_order hb (g.proper _ h).1).mp ba⟩
  have hc := (T.lower _).mpr o.1
  exact ⟨c,⟨hc,fun eq => KP.mem_irrefl_d T.W.kp _ (eq ▸ hc),(T.lower_order hc hb).mpr o.2⟩,u⟩

end ReadingRows
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
