import RestrictedRandomDense

/-! The two dense requirements are met over the prefix model. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Random
open Matrix Submatrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

variable {A' B' R' V' C' D' P' Q' S' T' F' G' X' Y' N' : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs
open FilterZF Stem.Limit
local_alias "mark" => Bounding.Mark_d M
local_alias "key" => Matrix.Triple_d M
local_alias "word" => Stem.Sequence pairs
open Prediction
open DiagramCodes InternalRelation
open CantorMass
theoremₛ nonempty (hw : M.IsOmega w) (pos : PositiveFamily_d pairs w T I V)
    (hx : M.mem X I) : ∃ x, M.mem x X := by
  obtain ⟨meas,big⟩ := pos.2.2.1 X hx
  apply Classical.byContradiction
  intro no
  apply big
  refine ⟨meas.1,fun k _ => ?_⟩
  obtain_dep ⟨U,⟨op,light⟩,_⟩ := empty_error Z hw T k
  exact ⟨U,op,light,fun x h => (no ⟨x,h⟩).elim⟩

variable (ord' : Order_d pairs w E S I V T)
include ord'

theoremₛ meet_prefix (gen : Generic_d M I V I Ω) (hn : M.mem n w) :
    ∃ Y, Ω Y ∧ FixedPrefix_d M n Y := by
  obtainₛ J,cut := ⟪Y ∈ I | FixedPrefix_d(n,Y)⟫
  obtain_dep ⟨X,gx⟩ := gen.inhabited
  obtain_dep ⟨Y,gy,hy⟩ := gen.meets X gx J (by
    intro U step
    obtain_dep ⟨A,ha,le,ok⟩ := ord'.2.1 n hn U step.1
    exact ⟨A,⟨ha,nz Z ha,le⟩,(cut A).mpr ⟨ha,ok⟩⟩)
  exact ⟨Y,gy,((cut Y).mp hy).2⟩

theoremₛ meet_code (gen : Generic_d M I V I Ω) (hf : M.mem f S) :
    ∃ Y, Ω Y ∧ Avoids_d pairs w E f Y := by
  obtainₛ J,cut := ⟪Y ∈ I | Avoids_d(w,E,f,Y)⟫ using pairs
  obtain_dep ⟨X,gx⟩ := gen.inhabited
  obtain_dep ⟨Y,gy,hy⟩ := gen.meets X gx J (by
    intro U step
    obtain_dep ⟨A,ha,le,ok⟩ := ord'.2.2 f hf U step.1
    exact ⟨A,⟨ha,nz Z ha,le⟩,(cut A).mpr ⟨ha,ok⟩⟩)
  exact ⟨Y,gy,((cut Y).mp hy).2⟩

theoremₛ join (hw : M.IsOmega w) (gen : Generic_d M I V I Ω)
    (gx : Ω X) (gy : Ω Y) : ∃ x, M.mem x X ∧ M.mem x Y := by
  obtain_dep ⟨U,gu,ux,uy⟩ := gen.directed X Y gx gy
  have hu := (gen.proper U gu).1
  obtain_dep ⟨x,hx⟩ := nonempty Z hw ord'.1 hu
  have le := ord'.1.2.2.2.1 U hu
  exact ⟨x,(le X (gen.proper X gx).1).mp ux x hx,(le Y (gen.proper Y gy).1).mp uy x hx⟩

end Guardrail.Random
end InfinitaryCombinatorics.CountableSupport
