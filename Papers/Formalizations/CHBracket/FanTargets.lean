import Formalizations.CHBracket.FanOrbit
import Formalizations.CHBracket.FanBlocks

/-!
# The selected clopens form an infinite ground target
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
namespace Guest
variable (δ : Guest S N w)
local notation "I" => pairing δ.source
local notation "J" => pairing δ.target
variable {p' s' E' : N.Domain}

theorem orbit_image (r : Orbit w g V) : Orbit (δ.e w) (δ.e g) (δ.e V) := by
  have k := ZF.modelsKP (ZFC.models_zf_l δ.source)
  obtain ⟨o,m,u⟩ := r.start
  refine ⟨δ.sub.mpr r.sub,⟨δ.e o,δ.mem.mpr m,?_⟩,?_,?_⟩
  · intro x h
    obtain ⟨_,y,_⟩ := (δ.all _ _).mp h
    exact u _ y
  · intro n v m l
    obtain ⟨i,j,a,rfl,rfl⟩ := image_entry_pull_l k δ.target.1 δ.e δ.inj δ.all l
    exact δ.mem.mpr (r.step _ (δ.mem.mp v) _ a)
  intro n v i b x j l
  obtain ⟨n',t,rfl⟩ := (δ.all _ _).mp v
  obtain ⟨i',j',a,rfl,rfl⟩ := image_entry_pull_l k δ.target.1 δ.e δ.inj δ.all l
  exact δ.sub.mpr (r.prior _ t _ (δ.mem.mp b) (δ.mem.mp x) _ a)

theorem nonempty (v : Perfect_d J (δ.e w) (δ.e B) (δ.e T) p')
    (d : δ.Blocks T K p' g F) (b : Rd_entry_d n C F) :
    ∃ x, S.mem x C := by
  have a := d.tests.input_mem_of_pairMember b
  obtain ⟨m,_,e⟩ := d.jumps.2.2 n a
  obtain ⟨_,t,_⟩ := v.2.2.2.1
  obtain ⟨s,h,l,_⟩ := BinaryTree.through δ.target δ.nat v t (δ.mem.mpr a)
  obtain ⟨_,_,x⟩ := d.split n m C e b
  obtain ⟨y,_,_,_,_,_,_,u,_⟩ := (x s h l).1
  obtain ⟨c,q,_⟩ := (δ.all C y).mp u
  exact ⟨c,q⟩

theorem distinct (v : Perfect_d J (δ.e w) (δ.e B) (δ.e T) p')
    (d : δ.Blocks T K p' g F) (r : Orbit w g V)
    (i : S.mem n V) (j : S.mem m V) (a : Rd_entry_d n C F) (b : Rd_entry_d m C F) : n = m := by
  have kp' := ZF.modelsKP (ZFC.models_zf_l δ.source)
  obtain ⟨x,k⟩ := δ.nonempty v d a
  obtain ⟨l,_,s⟩ := d.jumps.2.2 _ (r.sub _ i)
  obtain ⟨u,_,t⟩ := d.jumps.2.2 _ (r.sub _ j)
  obtain rfl := (d.level _ _ _ s a x k).2.length_eq δ.source.1 (d.level _ _ _ t b x k).2
  have o := δ.hw.isOrdinal kp'
  rcases KP.ordinal_trichotomy_l kp' (o.mem (r.sub _ i)) (o.mem (r.sub _ j)) with e|p|p
  · exact e
  · exact (KP.mem_irrefl_d kp' _ (r.prior _ j _ i p _ s _ (d.lt _ _ t))).elim
  exact (KP.mem_irrefl_d kp' _ (r.prior _ i _ j p _ t _ (d.lt _ _ s))).elim

theorem target_family (v : Perfect_d J (δ.e w) (δ.e B) (δ.e T) p')
    (r : Catalogue I w B T K c L) (d : δ.Blocks T K p' g F) (b : Orbit w g V) :
    ∃ U, S.mem U L ∧ ∀ C, S.mem C U ↔ ∃ n, S.mem n V ∧ Rd_entry_d n C F := by
  have z := ZFC.models_zf_l δ.source
  obtain ⟨G,t⟩ := ZF.exists_restriction z I F V
  have l := t.isSetFunctionFromTo d.tests b.sub
  obtain ⟨U,o⟩ := ZF.exists_range_of_setFunction z I l.1 l.2.1
  have f : S.IsSetInjectionFromTo I G V U := by
    refine ⟨⟨l.1,l.2.1,?_⟩,?_⟩
    · intro n hn
      obtain ⟨x,_,a⟩ := l.2.2 _ hn
      exact ⟨x,(o _).mpr ⟨n,a⟩,a⟩
    intro n m C a j
    obtain ⟨h,k⟩ := (t.2 _ _).mp a
    obtain ⟨u,y⟩ := (t.2 _ _).mp j
    exact δ.distinct v d b h u k y
  refine ⟨U,(r.targets U).mpr ⟨fun _ i => l.output_mem_of_pairMember ((o _).mp i).choose_spec,
    ?_⟩,fun C => (o C).trans (exists_congr (fun n => t.2 n C))⟩
  rintro ⟨n,a,k⟩
  exact Orbit.infinite δ.source δ.hw b d.jumps d.lt ⟨n,a,le_comp z ⟨G,f⟩ k⟩

end Guest
end Fan
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
