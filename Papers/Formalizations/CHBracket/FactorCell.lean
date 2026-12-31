import Formalizations.CHBracket.ArbitraryGround
import Formalizations.CHBracket.RowPatch

/-!
# The two coordinates of a successor condition

The prefix, name, and appended row all belong to the original model.
The forcing semantics of the name are taken over the prefix row.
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
namespace Blend
variable {α β γ δ η i j a b c d e f g k m n p q r s t u v w x y z
  D V W F G L H N J K T U O E : S.Domain}
open CountableModels.SetForcing

structure Transition (S : Structure.{1}) (γ B R D V : S.Domain) where
  z : S.Models ZFC
  count : Enumerated S
  b : S.Domain
  A : S.Domain
  T : S.Domain
  t : S.Domain
  W : S.Domain
  C : S.Domain
  H : S.Domain
  start : Row_stage_d S γ B R b
  finish : Cond_order_d S D V D
  link : Row_link_d (pairing z) γ B R D V
  name : Name_d S B T
  pool : Name_pool_d S B A t W
  two : Two_step_d S B R B b A T W C H
  code : Row_repr_d S γ t C H D V

namespace Transition
variable (J₀ : Transition S γ B R D V)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l J₀.z))
local notation "baseZF" => ZFC.models_zf_l J₀.z
variable {U₀ : S.Domain → Prop}
local notation "Ext" => J₀.extension U₀

abbrev extension (U₀ : S.Domain → Prop) := extension_l S baseZF B R B U₀

structure Cell (x s p : S.Domain) : Prop where
  pre : S.mem x B
  row : S.mem p D
  app : Row_append_d S γ J₀.t x s p

theorem next : Row_next_d S γ B R J₀.b J₀.A J₀.T J₀.t D V :=
  ⟨J₀.W,J₀.C,J₀.H,J₀.pool,J₀.two,J₀.code⟩

theorem decode (hp : S.mem p D) (xp : S.IsRestrictionOf I x p γ) :
    ∃ s, J₀.Cell x s p := by
  obtain ⟨s,j,_,m⟩ := Blend.append J₀.z J₀.start J₀.two J₀.code hp xp
  exact ⟨s,m.1,hp,j⟩

theorem read (hp : S.mem p D) : ∃ x s, J₀.Cell x s p := by
  obtain ⟨x,_,e⟩ := J₀.link.restrict _ hp
  exact ⟨x,J₀.decode hp e⟩

include J₀ in
theorem nonzero (hx : S.mem x B) : x ≠ B :=
  fun e => KP.mem_irrefl_d (ZF.modelsKP baseZF) B (e ▸ hx)

include J₀ in
theorem through (hx : S.mem x B) : ∃ U₀, Generic_d S B R B U₀ ∧ U₀ x := by
  obtain ⟨e,onto⟩ := J₀.count
  exact internal_generic_l J₀.start.order e onto hx (J₀.nonzero hx)

theorem generic_base (gen : Generic_d S B R B U₀) : U₀ J₀.b := by
  obtain ⟨x,hx⟩ := gen.inhabited
  exact gen.upward _ _ hx J₀.start.base (J₀.start.top _ (gen.proper _ hx).1)

theorem domain_name : Name_d S B J₀.A := ⟨_,J₀.two.root,J₀.two.closed⟩

namespace Cell
variable {J₀ : Transition S γ B R D V} (d₀ : J₀.Cell x s p)
include d₀

theorem cut : S.IsRestrictionOf (pairing J₀.z) x p γ :=
  ⟨(J₀.start.rows _ d₀.pre).graph,row_append_prefix_l
    (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l J₀.z)) γ) (J₀.start.rows _ d₀.pre) d₀.app⟩

theorem info : S.mem s J₀.W ∧ Mem_force_d S B R B x s J₀.A ∧
    ∃ i, S.mem i J₀.C ∧ KPair_d S i x s :=
  row_repr_decode_l (ZFC.models_zf_l J₀.z) J₀.start J₀.two J₀.code d₀.row d₀.pre d₀.app

theorem name : Name_d S B s := ⟨_,d₀.info.1,J₀.two.closed⟩

theorem order (d₁ : J₀.Cell y t q) :
    Entry_d S p q V ↔ Entry_d S x y R ∧ Rel_force_d S B R B J₀.T x s t := by
  obtain ⟨i,hi,e⟩ := d₀.info.2.2
  obtain ⟨j,hj,f⟩ := d₁.info.2.2
  obtain ⟨_,_,edges,ord⟩ := row_repr_map_l (ZFC.models_zf_l J₀.z) J₀.two J₀.start.rows J₀.code
  refine (ord i j p q ((edges _ _).mpr ⟨hi,x,s,e,d₀.app⟩)
    ((edges _ _).mpr ⟨hj,y,t,f,d₁.app⟩)).trans ((two_step_le_l J₀.two hi hj e f).trans ?_)
  exact ⟨fun h => ⟨h.1.2.2,h.2⟩,fun h => ⟨⟨d₀.pre,J₀.nonzero d₀.pre,h.1⟩,h.2⟩⟩

end Cell
end Transition
end Blend
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
