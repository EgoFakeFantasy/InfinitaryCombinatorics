import Formalizations.UniversalNull.FittedTrace

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open Prefix RandomInput Forest Insertion
variable {Φ Ψ Λ Ξ Δ Θ Φ₁ Ψ₁ Λ₁ Δ₁ y₁ B₁ G₁ H₁ N₁ O₁ : M.Domain}
variable {N₀ : Structure.{u}} (Z' : N₀.Models ZFC) (ι : M.Domain → N₀.Domain)
  (inj : Function.Injective ι) (all : ∀ q v, N₀.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
  (nat : N₀.IsOmega (ι w)) {P' A' B' X' Y' U' V' K' W' : N₀.Domain}
  (py' : N₀.IsPowerSetOf P' (ι w))
local_alias "tar" => kpair_interpretation_l N₀ Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "member" => image_member_l ι inj all

include Z hw py in
theoremₛ half_almost (low : AtMostHalf_d pairs w P U Y)
    (sub : Almost_d pairs w P X Y) : AtMostHalf_d pairs w P U X := by
  intro i hi
  obtain_dep ⟨j,sj,hj⟩ := hw.1.2 i hi
  obtain_dep ⟨V,A,B,ev,ca,cb,part,fit,cover⟩ := low j hj
  obtain_dep ⟨W,ew,out⟩ := sub j hj
  obtain_dep ⟨L,el,un⟩ := error_add Z hw py hj sj.predecessor_mem ev ew
  refine ⟨L,A,B,el,ca,cb,part,fit,?_⟩
  intro x hx xu off
  exact cover x (Classical.byContradiction (fun no => off ((un x).mpr (.inr (out x hx no)))))
    xu (fun h => off ((un x).mpr (.inl h)))

include Z hw py Z' inj all nat py' in
/-- At each precision pull back the clopen part witnessing the half bound.
The second part only meets the approximant on a small clopen set. -/
theoremₛ core_half (book : ClosedBook_d M w P K)
    (c : Cores_d N₀ (ι w) P' (ι K) (ι X) X') (mx : Meas_d pairs w P X)
    (cu : Clopen_d M w P U)
    (tu : ∀ x, M.mem x P → (N₀.mem (ι x) U' ↔ M.mem x U))
    (low : AtMostHalf_d tar (ι w) P' U' X') : AtMostHalf_d pairs w P U X := by
  intro i hi
  obtain_dep ⟨j,sj,hj⟩ := hw.1.2 i hi
  obtain_dep ⟨k,sk,hk⟩ := hw.1.2 j hj
  obtain_dep ⟨O,C,eo,cc,out⟩ := mx.2 k hk
  obtain_dep ⟨C',⟨cc',O',eo',out'⟩,tc⟩ := core_close_clopen Z hw py Z' ι inj all nat py'
    book c hk (A := C) ⟨cc,O,eo,out⟩
  obtain_dep ⟨V,A',B',ev,ca',cb',part',fit',cover⟩ := low (ι k) ((member).mpr hk)
  obtain_dep ⟨A,ca,ta⟩ := old_clopen Z Z' ι inj all hw nat py py' ca'
  obtain_dep ⟨B,cb,tb⟩ := old_clopen Z Z' ι inj all hw nat py py' cb'
  have part := trace_parts ι cu tu ca cb ta tb part'
  have fit := fits_trace Z hw py Z' ι inj all nat ca cb ta tb fit'
  obtainₛ H,cut := ⟪x ∈ C | x ∈ B⟫
  obtainₛ H',cut' := ⟪x ∈ C' | x ∈ B'⟫
  have ch := clopen_inter Z hw cc cb cut
  have ch' := clopen_inter Z' nat cc' cb' cut'
  have tr (x) (hx : M.mem x P) := (cut' (ι x)).trans
    ((and_congr (tc x hx) (tb x hx)).trans (cut x).symm)
  obtain_dep ⟨L,el,un⟩ := error_add Z' nat py' ((member).mpr hk)
    ((member).mpr sk.predecessor_mem) eo' ev
  have tiny : Tiny_d pairs w j H := by
    apply (check_tiny Z Z' ι inj all hw nat py ch.1 tr hj).mp
    apply el.2 H' ch'
    intro y hy
    obtain ⟨yc,yb⟩ := (cut' y).mp hy
    apply Classical.byContradiction
    intro no
    exact part'.2 y (cover y ((out' y (fun h => no ((un y).mpr (.inl h)))).mpr yc)
      ((part'.1 y).mpr (.inr yb)) (fun h => no ((un y).mpr (.inr h)))) yb
  have eh : Error_d pairs w P j H := ⟨open_of_clopen ch,light Z P tiny⟩
  obtain_dep ⟨T,et,union⟩ := error_add Z hw py hj sj.predecessor_mem
    (error_weaken Z eo (((hw.isOrdinal kp).mem hk).transitive.memberSubset sk.predecessor_mem)) eh
  refine ⟨T,A,B,et,ca,cb,part,fit,?_⟩
  intro x hx xu off
  have xc := (out x (fun h => off ((union x).mpr (.inl h)))).mp hx
  exact ((part.1 x).mp xu).resolve_right (fun h => off ((union x).mpr (.inr ((cut x).mpr ⟨xc,h⟩))))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
