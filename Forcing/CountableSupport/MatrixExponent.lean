import MatrixDensity
import DenseCodes
import YesMetaZFC.SetTheory.Card.ChoiceCardinality

/-! Cardinal arithmetic for the continuum of a Cohen matrix with arbitrary infinite length. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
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

variable {B' R' C' J' D' V' E' I' F' G' H' K' S' U' X' Y' : M.Domain}
local_alias "fin" => Finite_d pairs
local_alias "prod" => M.IsCartesianProduct pairs
/-- Any two different arguments give different function values
at a fixed coordinate. This uses choice only to select extensions
of the one-coordinate specification. -/
theoremₛ base_le_sequences (hw : M.IsOmega w) (space : M.IsFunctionSpace pairs S w γ) :
    card γ S := by
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  let ρ := (Definable.nilEnv w).push o
  let φ : BinarySchema 1 := { code := closedₛ entry_m (.bound 2) (.bound 1) .newest }
  have rel a f : φ.denote ρ a f ↔ ent o a f :=
    readₛ entry_sat_l M Z.1 ((ρ.push a).push f) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨u,fn,edge⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := γ) (Y := S) (by
    intro a ha
    obtain_dep ⟨g,fg,law⟩ := ZF.exists_constantFunction zf pairs (source := w) ha
    exact ⟨g,(space g).mpr fg,(rel a g).mpr ((law o a).mpr ⟨ho,rfl⟩)⟩)
  refine ⟨u,fn,?_⟩
  intro a b g ag bg
  exact ((space g).mp (fn.output_mem_of_pairMember ag)).1.2 o a b
    ((rel a g).mp (edge a g ag)) ((rel b g).mp (edge b g bg))

theoremₛ power_le_sequences (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w γ)
    (space : M.IsFunctionSpace pairs S w γ) (power : M.IsPowerSetOf Y w) : card Y S := by
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  obtain_dep ⟨l,s,hl⟩ := hw.1.2 o ho
  obtainₛ B,digits := ⟪{o,l}⟫
  obtainₛ A,binary := ⟪w ⟶ B⟫ using pairs
  have ne : o ≠ l := fun eq => empty o (eq.symm ▸ s.predecessor_mem)
  obtain_dep ⟨u,hu⟩ := ZF.equinumerous_powerSet_functionSpace zf pairs power digits ne binary
  have sub : M.MemberSubset B w := fun i hi =>
    ((digits i).mp hi).elim (fun h => h ▸ ho) (fun h => h ▸ hl)
  obtain_dep ⟨v,hv⟩ := ZF.exists_inclusionInjection zf pairs sub
  obtain_dep ⟨j,hj⟩ := inf.2
  obtain_dep ⟨k,hk⟩ := ZF.exists_compositionInjection zf pairs hv hj
  obtainₛ id',bij := ⟪idₛ(w)⟫ using pairs
  obtain_dep ⟨f,hf⟩ := ZF.exists_functionSpaceTransportInjection zf pairs binary space bij hk
  exact ZF.exists_compositionInjection zf pairs hu.1 hf

/-- Flatten (γ^ω)^ω by the actual internal pairing ω × ω ≃ ω. -/
theoremₛ flatten (hw : M.IsOmega w) (space : M.IsFunctionSpace pairs S w γ)
    (nest : M.IsFunctionSpace pairs Y w S) : M.Equinumerous pairs Y S := by
  obtainₛ X,sq := ⟪w × w⟫ using pairs
  obtainₛ U,fn := ⟪X ⟶ γ⟫ using pairs
  obtain_dep ⟨a,b,c,ha,hb,p,hc⟩ :=
    ZF.omega_selfMultiplication zf pairs hw (ZF.omega_cardinal_l pairs zf hw)
  obtain_dep ⟨i,hi⟩ := ha.2
  obtain_dep ⟨j,hj⟩ := hb.2
  have bij := (ZF.equinumerous_cartesianProduct zf pairs sq p hi hj).trans zf pairs
    (hc.2.symm zf pairs)
  exact (ZF.equinumerous_nestedFunctionSpace zf pairs space nest sq fn).trans zf pairs
    (ZF.equinumerous_functionSpace zf pairs fn space bij (Structure.Equinumerous.refl zf pairs γ))

/-- If |E| ≤ γ then the dense reading codes cost at most γ^ω.
There is no hypothesis on cf γ or on the old continuum. -/
theoremₛ sequence_codes (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w γ)
    (space : M.IsFunctionSpace pairs S w γ) (power : M.IsPowerSetOf Y w)
    (size : card E γ) (cross : prod X E Y) (code : M.IsFunctionSpace pairs C w X) :
    card C S := by
  obtain_dep ⟨α,h⟩ := ZFC.cardinal_rep_l pairs Z S
  obtain_dep ⟨k,hk⟩ := h.2.symm zf pairs
  obtain_dep ⟨l,hl⟩ := h.2
  obtain_dep ⟨d,hd⟩ := base_le_sequences Z hw space
  obtain_dep ⟨r,hr⟩ := ZF.exists_compositionInjection zf pairs hd hk.1
  obtain_dep ⟨u,hu⟩ := inf.2
  obtain_dep ⟨t,ht⟩ := size
  obtain_dep ⟨s,hs⟩ := power_le_sequences Z hw inf space power
  have big : M.IsInfiniteCardinal pairs w α :=
    ⟨h.1,ZF.exists_compositionInjection zf pairs hu hr⟩
  obtain_dep ⟨j,hj⟩ := ZF.infinite_product_l pairs zf hw big
    (ZF.exists_compositionInjection zf pairs ht hr)
    (ZF.exists_compositionInjection zf pairs hs hk.1) cross
  obtain_dep ⟨m,hm⟩ := ZF.exists_compositionInjection zf pairs hj hl.1
  obtainₛ N,nest := ⟪w ⟶ S⟫ using pairs
  obtainₛ id',bij := ⟪idₛ(w)⟫ using pairs
  obtain_dep ⟨i,hi⟩ := ZF.exists_functionSpaceTransportInjection zf pairs code nest bij hm
  obtain_dep ⟨v,hv⟩ := flatten Z hw space nest
  exact ZF.exists_compositionInjection zf pairs hi hv.1

end Matrix
end InfinitaryCombinatorics.CountableSupport
