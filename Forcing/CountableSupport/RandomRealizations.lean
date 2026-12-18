import RandomWindow

/-! The successful projected trial controls the entire finite window of its continuation. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomIteration
open RandomPreservation RandomCode RandomTree CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs

local_alias "mark" => Bounding.Mark_d M
local_alias "tagged" => RandomTree.Tag_d M
section
variable {L : Structure.{u}} (z₀ : L.Models ZFC) (e₀ : M.Domain → L.Domain)
    (inj : Function.Injective e₀)
    (all : ∀ a y, L.mem y (e₀ a) ↔ ∃ u, M.mem u a ∧ e₀ u = y)
    {F₀ : L.Domain}

include all in
theoremₛ image_tag (h : tagged a p H l) :
    RandomTree.Tag_d L (e₀ a) (e₀ p) (e₀ H) (e₀ l) := by
  obtain_dep ⟨u,au,ph⟩ := h
  exact ⟨e₀ u,image_kpair_l e₀ all au,image_kpair_l e₀ all ph⟩

include Z z₀ all in
theoremₛ trial_of_tag {y : L.Domain} (ny : Entry_d L (e₀ n) y F₀)
    (h : RandomTree.Tag_d L y (e₀ p) (e₀ H) (e₀ l)) :
    Trial M e₀ F₀ n p H l := by
  obtain_dep ⟨a,key⟩ := RandomTree.tag Z p H l
  have eq := tag_unique z₀ h (image_tag e₀ all key)
  exact ⟨a,key,eq ▸ ny⟩

include inj in
theoremₛ trial_unique (fn : L.IsSetFunction (pairing z₀) F₀)
    (h : Trial M e₀ F₀ n p H l) (h' : Trial M e₀ F₀ n q K j) :
    p = q ∧ H = K ∧ l = j := by
  obtain_dep ⟨a,ha,na⟩ := h
  obtain_dep ⟨c,hc,nc⟩ := h'
  exact tag_eq ha (inj (fn.2 _ _ _ na nc) ▸ hc)
end

variable {Ω : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B Ω

/-- At the successful index n of the projected trial, the selected
continuation has a common upper bound in Y, attained at i. Every
trial k realizes the avoidance requirement on the whole interval
[n,k). There is no need for k to be larger than n. -/
theoremₛ realize_window (hw : M.IsOmega w) (row : Row_stage_d M α B R b)
    (data : Context_d M a w B D V H p l i Y)
    (plan : Pledge_d (M := M) aPlan (Definable.nilEnv b) b B R m a K t)
    (gen : Generic_d M B R B Ω) (gm : Ω m)
    (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
    (chk : ∀ a c, Check_d M b a c → Qval_d M B R B Ω c (e a))
    (all : ∀ a y, y ∈ e a ↔ ∃ u, M.mem u a ∧ e u = y) (inj : Function.Injective e)
    (table : Decisions_d M w D V H) (dec : Decisions_d M w B R K)
    (safe : ∀ s, Ω s → Shield_d pairs w E J x n l K s)
    {F : (later).Domain} (tf : Qval_d M B R B Ω t F) :
    (∃ W, (later).IsSetFunctionFromTo (pairing ez) F (e w) W) ∧
    ∃ r, Active M B D V Ω r ∧ M.mem r Y ∧ ent r p V ∧
      ∀ k, M.mem k w → ∃ q, Active M B D V Ω q ∧ ent q r V ∧ (k = i → q = r) ∧
        Trial M e F k q H l ∧ Window_d pairs E J x n k l H q := by
  obtain_dep ⟨G,g,filter,⟨_,⟨W,fn⟩,y,yd,yy,ok,yp,slots⟩,read⟩ :=
    read_pledge Z row data plan gen gm ez e chk all tf
  have active := accepted_iff Z ez.1 e all inj filter D V
  have mem {a b} : e a ∈ e b ↔ M.mem a b := image_member_l e inj all
  have edge := image_entry_iff_l e inj all (KP.exists_pair kp) ez.1
  obtain ⟨r,hr,rfl⟩ := (all D y).mp yd
  refine ⟨⟨W,fn⟩,r,(active r).mp ⟨mem.mpr hr,ok⟩,mem.mp yy,(edge r p V).mpr yp,?_⟩
  intro k hk
  obtain_dep ⟨z,_,kz⟩ := fn.2.2 _ (mem.mpr hk)
  obtain_dep ⟨u,ud,key,acc,ur,eq,hit⟩ := slots _ z kz
  obtain ⟨q,hq,rfl⟩ := (all D u).mp ud
  exact ⟨q,(active q).mp ⟨mem.mpr hq,acc⟩,(edge q r V).mpr ur,
    fun ki => inj (eq (congrArg e ki)),trial_of_tag Z ez e all kz key,
    first_window Z hw hk gen gm dec safe ez e inj all filter read hit table hq⟩

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
