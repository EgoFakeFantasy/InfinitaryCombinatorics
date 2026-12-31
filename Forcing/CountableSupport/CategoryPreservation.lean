import CategoryReading
import CheckedLaw
import CategoryWitness

/-! Nonmeager sets survive countable support iterations with lifted traces. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace BaireCategory
variable {w θ U Q O I N z d l h g c κ A C L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f e t P W γ δ α : M.Domain}

open RowQuotient

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Nonmeager_d / nonmeager_m (w X) in M using I :=
  ⟪∃ S N, space_sat_l(w,S,N) ∧ positive_sat_l(w,S,N,X)⟫

def Property (L : Structure.{u}) (C : L.Models ZFC) : L.Domain → L.Domain → Prop :=
  Nonmeager_d (pairing C)

noncomputable def schema : BinarySchema 0 := { code := closedₛ nonmeager_m (.bound 1) .newest }

theoremₛ read (L : Structure.{u}) (C : L.Models ZFC) (η : Env L 2) :
    Formula.satisfies η schema.code.erase ↔ Property L C (η.bound 1) (η.bound 0) :=
  nonmeager_sat_l (pairing C) C.1 η (.bound 1) .newest

variable {G₀ : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D G₀

/-- The whole old family is still nonmeager. The lifted trace
hypothesis is used only in the nonzero case. -/
theoremₛ preserve_trace {n₀} {φ : BinarySchema (n₀+4)} {ρ : Env M n₀}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum) (hw : M.IsOmega w)
    (rule : Row_rule_d pairs true w φ ρ) (pr : Row_pr_rule_d pairs φ ρ)
    (it : Row_iteration_d pairs true w b φ ρ δ F T)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V T)
    (next : M.mem b γ → LiftedTraceSuccessors Z w b δ F T γ D V)
    (pos : Nonmeager_d pairs w X) (gen : Generic_d M D V D G₀) :
    Miller.CheckedAt Z Property w X b D V G₀ := by
  have row := it.1.stages γ D V hd hv
  by_cases nonempty : ∃ j, M.mem j γ
  case neg =>
    exact Miller.checked_zero Z Property schema.code.erase read
      (fun j hj => nonempty ⟨j,hj⟩) row gen pos
  have ord := it.1.conditions.1.mem ((it.1.conditions.2.2 γ).mpr ⟨D,hd⟩)
  have bg := ord.empty_mem_of_nonempty kp nonempty it.1.empty
  obtain_dep ⟨S,N,space,sub,positive⟩ := pos
  obtain_dep ⟨p,gp⟩ := gen.inhabited
  have gb := gen.upward p b gp row.base (row.top p (gen.proper p gp).1)
  obtain_dep ⟨e,chk,all,inj⟩ := check_map_l row.order zf gen gb
  have ez := preserves_zfc_l row.order Z gen
  have zn := ZFC.models_zf_l ez
  have nat := image_omega_l (hEN := ez.1) e inj all zf
    (internal_foundation_l row.order zf gen) hw
    (fun Y => KP.difference_exists_d (ZF.modelsKP zn) Y (e w))
  obtain_dep ⟨Y,fn⟩ := ZF.exists_functionSpace zn (pairing ez) (e w) (e w)
  refine ⟨ez,e,chk,e S,Y,⟨image_fseq_l zf zn e inj all hw nat space.1,fn⟩,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := (all X y).mp hy
    exact (fn (e x)).mpr (image_function_l e inj all ((space.2 x).mp (sub x hx)))
  rintro ⟨R,dense,miss⟩
  obtainₛ P,prod := ⟪w × S⟫ using pairs
  obtain_dep ⟨t,_,val⟩ := value_name_l (M := M) (B := D) (R := V) (z := D) (U := G₀) R
  obtain_dep ⟨H,K,bits,meaning⟩ := name_bits Z row.order P b t
  obtain_dep ⟨x,hx,hit⟩ := trace_witness Z enum onto hw rule pr it bg hd hv (next bg)
    gen space.1 positive H
  exact miss (e x) ((image_member_l e inj all).mpr hx)
    (read_meets Z ez e inj all gen prod bits dense
      (fun u hu => (meaning G₀ gen gb e chk R val u hu).1) hit)

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
