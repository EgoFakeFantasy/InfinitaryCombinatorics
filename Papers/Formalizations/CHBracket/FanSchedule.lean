import Formalizations.CHBracket.FanTargets

/-!
# Reading a ground schedule in the model of the perfect tree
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

variable {κ X Y A B R C Q : S.Domain}
open InfinitaryCombinatorics.CountableSupport.BinaryTree
namespace Fan
variable {w U T L E F G D H K I₀ p q r s t u v x y z n m l k i j a b : S.Domain}
local_alias "perf" => Perfect_d pairs w B T p
variable {c d h f g M N₀ V : S.Domain}
variable {N : Structure.{1}}

structure Schedule (I : kpair_convention_l.Interpretation S) (w p g F V U : S.Domain) : Prop where
  orbit : Orbit w g V
  listed : ∀ C, S.mem C U ↔ ∃ n, S.mem n V ∧ Rd_entry_d n C F
  more : ∀ n, S.mem n V → ∃ m C, Rd_entry_d n m g ∧ Rd_entry_d n C F
  jump : ∀ n x y, Rd_entry_d n x g → Rd_entry_d n y g → x = y
  test : ∀ n x y, Rd_entry_d n x F → Rd_entry_d n y F → x = y
  lt : ∀ n m, Rd_entry_d n m g → S.mem n m
  height : ∀ n m C, Rd_entry_d n m g → Rd_entry_d n C F →
    ∀ x, S.mem x C → S.IsSequenceOfLength I x m
  split : ∀ n m C, Rd_entry_d n m g → Rd_entry_d n C F → Forked_d I p n m C


namespace Guest
variable (δ : Guest S N w)
local notation "I" => pairing δ.source
local notation "J" => pairing δ.target
variable {p' s' E' : N.Domain}

theorem schedule (r : Catalogue I w B T K c L)
    (v : Perfect_d J (δ.e w) (δ.e B) (δ.e T) p') :
    ∃ U, S.mem U L ∧ ∃ g F V, Schedule J (δ.e w) p' (δ.e g) (δ.e F) (δ.e V) (δ.e U) := by
  have k := ZF.modelsKP (ZFC.models_zf_l δ.source)
  obtain ⟨g,F,d⟩ := δ.blocks r v
  obtain ⟨V,o⟩ := orbit δ.source δ.hw d.jumps d.lt
  obtain ⟨U,a,b⟩ := δ.target_family v r d o
  have z : N.IsSetFunctionFromTo J (δ.e g) (δ.e w) (δ.e w) :=
    image_function_l δ.e δ.inj δ.all d.jumps
  have y : N.IsSetFunctionFromTo J (δ.e F) (δ.e w) (δ.e K) :=
    image_function_l δ.e δ.inj δ.all d.tests
  have ov := δ.orbit_image o
  refine ⟨U,a,g,F,V,ov,?_,?_,z.1.2,y.1.2,?_,?_,?_⟩
  · intro C
    constructor
    · intro m
      obtain ⟨x,q,rfl⟩ := (δ.all _ _).mp m
      obtain ⟨i,t,f⟩ := (b _).mp q
      exact ⟨δ.e i,δ.mem.mpr t,δ.entry.mp f⟩
    rintro ⟨i,m,f⟩
    obtain ⟨n,c,l,rfl,rfl⟩ := image_entry_pull_l k δ.target.1 δ.e δ.inj δ.all f
    exact δ.mem.mpr ((b _).mpr ⟨n,δ.mem.mp m,l⟩)
  · intro n m
    obtain ⟨x,_,l⟩ := z.2.2 _ (ov.sub n m)
    obtain ⟨C,_,h⟩ := y.2.2 _ (ov.sub n m)
    exact ⟨x,C,l,h⟩
  · intro n m i
    obtain ⟨n',m',h,rfl,rfl⟩ := image_entry_pull_l k δ.target.1 δ.e δ.inj δ.all i
    exact δ.mem.mpr (d.lt _ _ h)
  · intro n m C h l x i
    obtain ⟨n',m',j,rfl,rfl⟩ := image_entry_pull_l k δ.target.1 δ.e δ.inj δ.all h
    obtain ⟨n'',c',u,e,rfl⟩ := image_entry_pull_l k δ.target.1 δ.e δ.inj δ.all l
    obtain rfl := δ.inj e
    obtain ⟨s,t,rfl⟩ := (δ.all _ _).mp i
    obtain ⟨a',b'⟩ := d.level _ _ _ j u s t
    exact (δ.length r.space a').mpr b'
  intro n m C h l
  obtain ⟨n',m',j,rfl,rfl⟩ := image_entry_pull_l k δ.target.1 δ.e δ.inj δ.all h
  obtain ⟨n'',c',u,e,rfl⟩ := image_entry_pull_l k δ.target.1 δ.e δ.inj δ.all l
  obtain rfl := δ.inj e
  exact d.split _ _ _ j u

end Guest
end Fan
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
