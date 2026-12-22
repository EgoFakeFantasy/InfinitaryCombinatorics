import Formalizations.UniversalNull.PreparationSubset
import Formalizations.UniversalNull.EscapeTransfer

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
variable {Ω : M.Domain → Prop}
variable (prep : Prepared pairs w a B R D S) (gen : Generic_d M B R B Ω)
local_alias "target" => extension_l M (ZFC.models_zf_l Z) B R B Ω
local_alias "loc" => extension_l M (ZFC.models_zf_l Z) e V e (fun p => M.mem p e ∧ Ω p)
variable (gb : Ω b) (ι : M.Domain → (target).Domain)
variable (chk : ∀ x t, Check_d M b x t → Qval_d M B R B Ω t (ι x))
variable (full : ∀ x y, (target).mem y (ι x) ↔ ∃ i, M.mem i x ∧ ι i = y)
variable (inj : Function.Injective ι)
local_alias "ez" => preserves_zfc_l prep.sys.order Z gen

open Samples

variable (L₀ : kpair_convention_l.Interpretation M) in
set_predicate Priced_d / priced_m (w D R) in M using L₀ :=
  ⟪∀ e ∈ D, ∃ V p J F I L, (∀ x y, entry_sat_l(x,y,V) ↔
    x ∈ e ∧ y ∈ e ∧ entry_sat_l(x,y,R)) ∧ p ∈ e ∧
    (∀ q ∈ e, entry_sat_l(q,p,V)) ∧ directedPanel_sat_l(e,V,J,F) ∧
    trials_sat_l(w,J,I,L) ∧ Samples.positive_sat_l(w,e,e,L,F)⟫

theoremₛ trim_graph (pr : prod X I J) (s : M.Domain) :
    ∃ Y, M.MemberSubset Y X ∧ ∀ i, M.mem i I → ∀ j, M.mem j J → (ent i j s ↔ ent i j Y) := by
  obtainₛ Y,cut := ⟪p ∈ X | p ∈ s⟫
  refine ⟨Y,fun p hp => ((cut p).mp hp).1,?_⟩
  intro i hi j hj
  exact ⟨fun ⟨p,ip,ps⟩ => ⟨p,ip,(cut p).mpr ⟨(pr p).mpr ⟨i,hi,j,hj,ip⟩,ps⟩⟩,
    fun ⟨p,ip,py⟩ => ⟨p,ip,((cut p).mp py).2⟩⟩

include prep gen gb chk full inj in
/-- The same ground family works against every slalom in the combined
extension. Its ambient set may have members outside the square of omega. -/
theoremₛ combined_escape (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (prices : Priced_d pairs w D R) (space : M.IsFunctionSpace pairs A w w) :
    OldEscape_d (pairing ez) (ι A) (ι w) := by
  have hw := prep.omega
  have nat := image_omega_kp_l ι inj full zf (ZF.modelsKP (ZFC.models_zf_l ez)) hw
  constructor
  · intro y hy
    obtain_dep ⟨g,hg,rfl⟩ := (full A y).mp hy
    exact image_function_l ι inj full ((space g).mp hg)
  intro s lim
  obtainₛ X,pr := ⟪w × w⟫ using pairs
  have sm := ZF.infinite_product_l pairs zf hw prep.inf prep.inf.2 prep.inf.2 pr
  obtain_dep ⟨Y,sub,agree⟩ := trim_graph ez (image_product_l ι inj full pr) s
  obtain_dep ⟨d,hd,bd⟩ := prep.sys.located b (gen.proper b gb).1 (gen.proper b gb).2
  obtain_dep ⟨e,he,_,⟨q,hq,gq⟩,read⟩ :=
    read_subset Z prep gen gb ι chk full hd ⟨b,bd,gb⟩ sm sub
  obtain_dep ⟨V,p,J,F,I,L,rel,hp,top,panel,tr,pos⟩ := prices e he
  have gp := gen.upward q p gq (prep.sys.inside e he p hp).1 ((rel q p).mp (top q hq)).2.2
  obtain_dep ⟨localGen,j,m,checks,all,one,all',one',comm,T,_,ty⟩ := read V rel p hp gp
  have ord := prep.sys.restricted_order Z he rel
  have z' := preserves_zfc_l ord Z localGen
  have smallNat := image_omega_kp_l j one all zf (ZF.modelsKP (ZFC.models_zf_l z')) hw
  have old := old_escape Z enum onto hw ord hp top panel tr pos localGen j checks all one space
  have limit : RowLimit_d (pairing ez) (m T) (m (j w)) := by
    rw [ty,comm]
    intro n hn
    obtain_dep ⟨K,le,cap⟩ := lim n hn
    exact ⟨K,le,fun i hi ni => cap i hi ((agree n hn i hi).mpr ni)⟩
  obtain_dep ⟨g,hg,good⟩ := pass_slot z' ez m one' all' smallNat
    (show (target).IsOmega (m (j w)) by rw [comm]; exact nat) old limit
  rw [comm] at hg
  rw [comm,ty] at good
  refine ⟨g,hg,?_⟩
  intro k hk
  obtain_dep ⟨n,hn,nk,i,hi,ni,no⟩ := good k hk
  exact ⟨n,hn,nk,i,hi,ni,fun a => no ((agree n hn i hi).mp a)⟩

theoremₛ ccc_of_prices (hw : M.IsOmega w) (sys : Fibres M B R B D S)
    (prices : Priced_d pairs w D R) (he : M.mem e D) : Ccc_d M pairs w e R B := by
  obtain_dep ⟨V,_,J,F,_,_,rel,_,_,panel,tr,pos⟩ := prices e he
  intro X anti
  apply count_votes Z hw tr (F := F)
  · intro x hx
    have xe := (anti.1 x hx).1
    exact pos x xe (fun eq => KP.mem_irrefl_d kp e (eq ▸ xe))
  rintro x hx y hy t ht ⟨U,tu,xu⟩ ⟨W,tw,yw⟩
  obtain_dep ⟨A,_,base,uniq⟩ := panel t ht
  have u := uniq U tu
  have v := uniq W tw
  obtain_dep ⟨p,pa,px,py⟩ := base.2.2.2 x (u ▸ xu) y (v ▸ yw)
  have pe := base.1 p pa
  exact anti.2 x y hx hy ⟨p,⟨pe,(sys.inside e he p pe).2,((rel p x).mp px).2.2⟩,
    ((rel p y).mp py).2.2⟩

theoremₛ prepare (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w a)
    (unc : ¬ card a w) (sys : Fibres M B R B D S)
    (prices : Priced_d pairs w D R) (strat : ∀ e, M.mem e D → ∃ H, Strategy_d pairs D S e a H) :
    Prepared pairs w a B R D S :=
  ⟨sys,hw,inf,unc,fun _ he => ccc_of_prices Z hw sys prices he,strat⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
