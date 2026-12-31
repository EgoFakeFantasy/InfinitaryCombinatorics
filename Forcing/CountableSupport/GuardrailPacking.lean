import GuardrailSparse
import FiniteCharacter
import SubmatrixOpposite
import HullSimultaneous
import HullOneRound
import HullTargets
import GuardrailLaw

/-! Maximal disjoint petals by the existing internal finite-character theorem. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail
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
variable (M : Structure.{u}) in
/-- Supports are represented by incidence in T, so repeated
supports at distinct indices are allowed. -/
set_predicate Packed_d / packed_m (R T X) in M :=
  ⟪∀ i ∈ X, ∀ j ∈ X, ¬ Formula.satisfies_extensionalEq_iff_eq(i,j) →
    ∀ x, entry_sat_l(i,x,T) → entry_sat_l(j,x,T) → x ∈ R⟫

theoremₛ finite_pair (hw : M.IsOmega w) (p : ∀ z, M.mem z B ↔ z = i ∨ z = j) :
    fin w B := by
  obtainₛ E,nil := ⟪∅[M]⟫
  obtain_dep ⟨U,u⟩ := insert_one Z E i
  have fu := ZF.finite_insert_l pairs zf hw (ZF.finite_empty_l pairs zf hw nil) u
  exact ZF.finite_insert_l pairs zf hw fu (Y := B) (a := j) fun z =>
    (p z).trans (or_congr ⟨fun eq => (u z).mpr (.inr eq),
      fun h => ((u z).mp h).resolve_left (nil z)⟩ Iff.rfl)

include Z in
/-- Finite character suffices for packing. We never well-order
the collection of externally visible rows. -/
theoremₛ pack (hw : M.IsOmega w) (R T B : M.Domain) :
    ∃ U, M.MemberSubset U B ∧ Packed_d M R T U ∧
      ∀ j, M.mem j B → ¬ M.mem j U → ∃ i, M.mem i U ∧ ∃ x, ent i x T ∧ ent j x T ∧ ¬ M.mem x R := by
  obtainₛ P,py := ⟪𝒫(B)⟫
  obtainₛ E,cut := ⟪A ∈ P | Packed_d(R,T,A)⟫
  obtainₛ O,nil := ⟪∅[M]⟫
  have inside A (h : M.mem A E) := (py A).mp ((cut A).mp h).1
  have seed := (cut O).mpr ⟨(py O).mpr (fun i hi => (nil i hi).elim),
    fun i hi => (nil i hi).elim⟩
  have close : FiniteCharacter.Closed pairs w B E := by
    refine fun G sub loc => ⟨G,(cut G).mpr ⟨(py G).mpr sub,?_⟩,fun _ h => h⟩
    intro i hi j hj ne
    obtainₛ K,xy := ⟪{i,j}⟫
    obtain_dep ⟨H,hh,both⟩ := loc K
      (fun z hz => ((xy z).mp hz).elim (fun e => e.symm ▸ hi) (fun e => e.symm ▸ hj))
      (finite_pair Z hw xy)
    exact ((cut H).mp hh).2 i (both i ((xy i).mpr (.inl rfl))) j
      (both j ((xy j).mpr (.inr rfl))) ne
  obtain_dep ⟨U,hu,maxi⟩ := FiniteCharacter.maximal Z hw inside ⟨O,seed⟩ close
  have sep := ((cut U).mp hu).2
  refine ⟨U,inside U hu,sep,fun j hj out => ?_⟩
  apply Classical.byContradiction
  intro no
  obtain_dep ⟨A,add⟩ := insert_one Z U j
  apply out
  refine maxi A ?_ (fun i hi => (add i).mpr (.inl hi)) j ((add j).mpr (.inr rfl))
  refine (cut A).mpr ⟨(py A).mpr (fun i hi => ((add i).mp hi).elim (inside U hu i)
    (fun h => h.symm ▸ hj)),?_⟩
  intro k hk l hl ne x kx lx
  apply Classical.byContradiction
  intro miss
  rcases (add k).mp hk with ku | rfl <;> rcases (add l).mp hl with lu | rfl
  · exact miss (sep k ku l lu ne x kx lx)
  · exact no ⟨k,ku,x,kx,lx,miss⟩
  · exact no ⟨l,lu,x,lx,kx,miss⟩
  exact ne rfl

end Guardrail
end InfinitaryCombinatorics.CountableSupport
