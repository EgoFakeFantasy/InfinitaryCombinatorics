import CategoryTrace
import TraceMeeting

/-! One old witness for all rows, obtained in the given generic. -/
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

open RowQuotient Bounding

/-- The witness need not be an element of the first hull. The second
hull only needs to see its list of requests. -/
theoremₛ trace_witness {n} {φ : BinarySchema (n+4)} {ρ : Env M n}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum) (hw : M.IsOmega w)
    (rule : Row_rule_d pairs true w φ ρ) (pr : Row_pr_rule_d pairs φ ρ)
    (it : Row_iteration_d pairs true w b φ ρ δ F T)
    (bg : M.mem b γ) (hd : Entry_d M γ D F) (hv : Entry_d M γ V T)
    (next : LiftedTraceSuccessors Z w b δ F T γ D V) {G : M.Domain → Prop}
    (gen : Generic_d M D V D G) (words : Fseq_space_d pairs w w S)
    (pos : ¬ Meager_d M w S X) (H : M.Domain) :
    ∃ x, M.mem x X ∧ ∀ i, M.mem i w → ∃ r, G r ∧ Enter_d M S D V H x i r := by
  obtain_dep ⟨Y,count,seed⟩ := decision_seed Z hw words D H
  obtainₛ A,mem := ⟪m ∈ D | ∃ x ∈ X, ∃ N W, traceMaster_sat_l(D,V,N,W,m) ∧
    ∀ i ∈ w, ∃ E ∈ W, traceDense_sat_l(D,V,N,E) ∧ ∀ r ∈ E, enter_sat_l(S,D,V,H,x,i,r)⟫
  obtain_dep ⟨a,ga⟩ := gen.inhabited
  obtain_dep ⟨m,gm,ma⟩ := gen.meets a ga A (by
    intro p hp
    obtain_dep ⟨m,md,mp,ok⟩ := meet_requests Z enum onto hw rule pr it bg hd hv next hp.1 count
      (Enter_d M S D V H) (X := X) (by
        intro N hn sub closed
        apply category_requests Z hw (it.1.stages γ D V hd hv).order pos hn _ closed
        intro i hi t ht
        obtain_dep ⟨L,hl,law⟩ := seed i hi t ht
        exact ⟨L,sub L hl,law⟩)
    exact ⟨m,⟨md,fun eq => KP.mem_irrefl_d kp D (eq ▸ md),mp⟩,(mem m).mpr ⟨md,ok⟩⟩)
  obtain_dep ⟨_,x,hx,N,W,master,req⟩ := (mem m).mp ma
  refine ⟨x,hx,fun i hi => ?_⟩
  obtain_dep ⟨E,ew,dense,good⟩ := req i hi
  obtain_dep ⟨r,_,hr,gr⟩ := trace_generic Z gen gm master ew dense
  exact ⟨r,gr,good r hr⟩

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
