import Formalizations.UniversalNull.StepImage

/-! A common extension in the new iteration gives a common old condition whose first coordinate still survives. -/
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
open Forest Insertion
variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (e : M.Domain → N₁.Domain)
    (inj : Function.Injective e) (full : ∀ q v, N₁.mem v (e q) ↔ ∃ x, M.mem x q ∧ e x = v)
    {P' Q' S' R' : N₁.Domain}
local_alias "target" => kpair_interpretation_l N₁ Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l e inj full (KP.exists_pair kp) Z'.1
open RandomInput
variable {A' T' t' W' b' C' V' J' H' X' Y' : N₁.Domain}
    (oc : Cond_order_d M C S C) (names : FactorNames_d M C S A T t)
    (step : Two_step_d M C S C b A T W X V) (big : Cond_order_d M X V X)
    (small : Cond_order_d N₁ P' S' P') (next : FactorNames_d N₁ P' S' A' T' t')
    (pool : Name_pool_d N₁ P' A' t' W') (step' : Two_step_d N₁ P' S' P' b' A' T' W' X' V')
    (high : ∀ x, N₁.mem x P' → Entry_d N₁ x b' S')
    (view : PoolView Z Z' e C S W P' S' H')
    {Ξ : N₁.Domain → Prop} (gg : Generic_d N₁ P' S' P' Ξ)
local_alias "zf₁" => ZFC.models_zf_l Z'
local_alias "orig" => fun p => Ξ (e p)
local_alias "oldU" => extension_l M zf C S C orig
local_alias "newU" => extension_l N₁ zf₁ P' S' P' Ξ
local_alias "oldV" => Qval_d M C S C orig
local_alias "newV" => Qval_d N₁ P' S' P' Ξ
variable (gc : Generic_d M C S C orig)
    (m : (oldU).Domain → (newU).Domain)
    (rel : ∀ x y, (oldU).mem x y ↔ (newU).mem (m x) (m y))
    (mi : Function.Injective m) (mo : Function.Surjective m)
variable (fj : N₁.IsSetFunctionFromTo target J' (e W) W')
    (rep : ∀ s r, Entry_d N₁ s r J' → PoolRow_d N₁ r s H' A' P' S')
variable (enum : Nat → N₁.Domain) (onto : Function.Surjective enum)
    {s' u' p' q' : N₁.Domain}
local_alias "nen" => Entry_d N₁
local_alias "pmem" => Mem_force_d M C S C
variable (src : ∀ x, N₁.mem x P' → ∃ p, M.mem p C ∧ e p = x)
    (op : ∀ p q, N₁.mem (e p) P' → N₁.mem (e q) P' → (nen (e p) (e q) S' ↔ ent p q S))
    (dst : ∀ x, N₁.mem x Q' ↔ ∃ y p s,
      M.mem y X ∧ KPair_d M y p s ∧ N₁.mem (e p) P' ∧ e y = x)
    (oq : ∀ x y, N₁.mem (e x) Q' → N₁.mem (e y) Q' → (nen (e x) (e y) R' ↔ ent x y V))
variable {I' : N₁.Domain}
    (fi : N₁.IsSetFunctionFromTo target I' Q' X') (law : StepImage M N₁ e X P' J' I')
    {x' y' v' : N₁.Domain}

include oc names step big small next step' view fj rep enum onto dst oq fi law in
theoremₛ step_reflect {a' z' x' y' : N₁.Domain} (ax : nen a' x' I') (by' : nen z' y' I')
    (cmp : Cmp_d N₁ X' V' X' x' y') : Cmp_d N₁ Q' R' Q' a' z' := by
  obtain_dep ⟨a,p,s,s',ha,ps,hp,ss,px,rfl⟩ := (law _ _).mp ax
  obtain_dep ⟨b,q,t,t',hb,qt,hq,tt,qy,rfl⟩ := (law _ _).mp by'
  obtain_dep ⟨x,hx,xy⟩ := cmp
  obtain_dep ⟨r,u,ru,uw,rb,mem⟩ := (step'.conditions _).mp hx.1
  obtain ⟨rp,le₁⟩ := (two_step_le_l step' hx.1 (fi.output_mem_of_pairMember ax) ru px).mp hx.2.2
  obtain ⟨rq,le₂⟩ := (two_step_le_l step' hx.1 (fi.output_mem_of_pairMember by') ru qy).mp xy
  obtain_dep ⟨Ξ,gg,gr⟩ := internal_generic_l small enum onto rb.1 rb.2.1
  have gp := gg.upward _ _ gr hp rp.2.2
  have gq := gg.upward _ _ gr hq rq.2.2
  obtain_dep ⟨gc,m,rel,mi,mo,_,vals⟩ := pool_images Z Z' e oc names small next step' view gg fj rep
  obtain_dep ⟨A₀,va⟩ := name_value_l (R := S) (z := C) (U := orig) names.1
  obtain_dep ⟨T₀,vt⟩ := name_value_l (R := S) (z := C) (U := orig) names.2.1
  obtain ⟨ma,mt,read⟩ := vals _ _ va vt
  obtain ⟨sw,_,ms⟩ := (two_step_mem_l step ps).mp ha
  obtain ⟨tw,_,mt'⟩ := (two_step_mem_l step qt).mp hb
  obtain_dep ⟨v,vs⟩ := name_value_l (R := S) (z := C) (U := orig)
    (show Name_d M C s from ⟨W,sw,step.closed⟩)
  obtain_dep ⟨w,wt⟩ := name_value_l (R := S) (z := C) (U := orig)
    (show Name_d M C t from ⟨W,tw,step.closed⟩)
  have mv := read _ _ _ vs ((qval_mem_forcing_l oc zf gc vs va).mp ⟨p,gp,ms⟩) ss
  have mw := read _ _ _ wt ((qval_mem_forcing_l oc zf gc wt va).mp ⟨q,gq,mt'⟩) tt
  obtain_dep ⟨d,vu⟩ := name_value_l (R := S') (z := P') (U := Ξ)
    (show Name_d N₁ P' u from ⟨W',uw,step'.closed⟩)
  obtain_dep ⟨i,rfl⟩ := mo d
  have hi := (rel _ _).mpr ((qval_mem_forcing_l small zf₁ gg vu ma).mp ⟨r,gr,mem⟩)
  have ed := onto_entries (preserves_zfc_l oc Z gc) (preserves_zfc_l small Z' gg) m mi mo rel
  have iv := (ed _ _ _).mpr ((rel_force_truth_l small zf₁ gg vu mv mt).mp ⟨r,gr,le₁⟩)
  have iw := (ed _ _ _).mpr ((rel_force_truth_l small zf₁ gg vu mw mt).mp ⟨r,gr,le₂⟩)
  obtain_dep ⟨j,k,l,jk,gk,_,ja,jb⟩ := two_step_common_l oc zf gc step big va vt ha hb ps qt
    gp gq vs wt hi iv iw
  have hj := (dst _).mpr ⟨j,k,l,ja.1,jk,(gg.proper _ gk).1,rfl⟩
  exact ⟨e j,⟨hj,proper Z' hj,(oq _ _ hj (fi.input_mem_of_pairMember ax)).mpr ja.2.2⟩,
    (oq _ _ hj (fi.input_mem_of_pairMember by')).mpr jb.2.2⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
