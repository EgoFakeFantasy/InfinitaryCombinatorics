import Formalizations.UniversalNull.TraceOpen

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
open RandomInput

variable (J₀ : kpair_convention_l.Interpretation M) in
set_predicate Cheap_d / cheap_m (w i b) in M using J₀ :=
  ⟪∃ l ∈ w, Formula.satisfies_isSuccessor_iff(l,i) ∧ tiny_sat_l(w,l,b)⟫

def Growing (M : Structure.{u}) (w a T H : M.Domain) :=
  ∀ α, M.mem α a → ∀ i, M.mem i w → ∀ n, M.mem n w →
    ∀ j, M.mem j w → M.mem n j → ∀ b, M.mem b T → LayerEntry_d M H α i n b →
      ∀ c, M.mem c T → LayerEntry_d M H α i j c → M.MemberSubset b c

def Covered (J₀ : kpair_convention_l.Interpretation M) (w a T H x : M.Domain) :=
  ∃ α, M.mem α a ∧
    (∀ i, M.mem i w → ∀ n, M.mem n w →
      ∃ b, M.mem b T ∧ LayerEntry_d M H α i n b ∧ Cheap_d J₀ w i b) ∧
    ∀ i, M.mem i w → ∃ n, M.mem n w ∧ Reached_d M w T H α i n x

include hw in
theoremₛ layer_table (dense : DenseReals_d M w P Q) (size : card F a)
    (null : ∀ X, M.mem X F → Null_d pairs w P X)
    (cover : ∀ x, M.mem x U → ∃ X, M.mem X F ∧ M.mem x X)
    (I : M.Domain) (keys : ∀ v α i n b, M.mem α a → M.mem i w → M.mem n w →
      M.mem b T → LayerKey_d M v α i n b → M.mem v I)
    (trace : ∀ i, M.mem i w → ∀ V, Clopen_d M w P V → Cheap_d pairs w i V →
      ∃ b, M.mem b T ∧ Cheap_d pairs w i b ∧ ∀ y, M.mem y b ↔ M.mem y Q ∧ M.mem y V) :
    ∃ H, Growing M w a T H ∧ ∀ x, M.mem x U → Covered pairs w a T H x := by
  obtain_dep ⟨f,idx⟩ := size
  obtain_dep ⟨L,pick,unique⟩ := uniform_open Z hw null
  obtainₛ H,cut := ⟪v ∈ I | layerRecord_sat_l(F,f,L,P,Q,T,w,v)⟫
  have row (X : M.Domain) (hX : M.mem X F) (α : M.Domain) (xa : ent X α f)
      (i : M.Domain) (hi : M.mem i w) (n : M.Domain) (hn : M.mem n w) (b : M.Domain)
      (hb : M.mem b T) : LayerEntry_d M H α i n b ↔ ∃ O, Answer_d M L X i O ∧
        ∀ y, M.mem y b ↔ M.mem y Q ∧ Inside_d M P O n y := by
    constructor
    · rintro ⟨v,hv,vk⟩
      obtain_dep ⟨_,Y,_,β,yb,j,_,O,yo,m,_,u,_,uk,rule⟩ := (cut v).mp hv
      obtain_dep ⟨rfl,rfl,rfl,rfl⟩ := key_injective vk uk
      have eq := idx.2 X Y _ xa yb
      subst Y
      exact ⟨O,yo,rule⟩
    rintro ⟨O,xo,rule⟩
    obtain_dep ⟨v,vk⟩ := layer_key Z α i n b
    exact ⟨v,(cut v).mpr ⟨keys v α i n b (idx.1.output_mem_of_pairMember xa) hi hn hb vk,
      X,hX,α,xa,i,hi,O,xo,n,hn,b,hb,vk,rule⟩,vk⟩
  refine ⟨H,?_,?_⟩
  · intro α ha i hi n hn j hj nj b hb eb c hc ec
    by_cases occ : ∃ X, M.mem X F ∧ ent X α f
    · obtain_dep ⟨X,hX,xa⟩ := occ
      obtain_dep ⟨O,io,r⟩ := (row X hX α xa i hi n hn b hb).mp eb
      obtain_dep ⟨O',io',r'⟩ := (row X hX α xa i hi j hj c hc).mp ec
      have eq := unique _ _ _ _ io io'
      subst O'
      intro y hy
      obtain_dep ⟨yq,inside⟩ := (r y).mp hy
      exact (r' y).mpr ⟨yq,fun z hz yz => inside z hz
        (trim (((hw.isOrdinal kp).mem hj).transitive.memberSubset nj) yz)⟩
    obtain_dep ⟨v,hv,vk⟩ := eb
    obtain_dep ⟨_,Y,hY,β,yb,_,_,_,_,_,_,_,_,uk,_⟩ := (cut v).mp hv
    exact (occ ⟨Y,hY,(key_injective uk vk).1 ▸ yb⟩).elim
  intro x hx
  obtain_dep ⟨X,hX,xX⟩ := cover x hx
  obtain_dep ⟨α,ha,xa⟩ := idx.1.2.2 X hX
  have xp := (null X hX).1 x xX
  have get (i : M.Domain) (hi : M.mem i w) (n : M.Domain) (hn : M.mem n w)
      (O : M.Domain) (io : Answer_d M L X i O) (l : M.Domain) (hl : M.mem l w)
      (sl : M.SuccessorOf l i) (small : Light_d pairs w P l O) :
      ∃ b, M.mem b T ∧ LayerEntry_d M H α i n b ∧ Cheap_d pairs w i b ∧
        (Inside_d M P O n x → InTree_d M w b x) := by
    obtain_dep ⟨V,lv⟩ := layer Z P O n
    have cl := clopen_layer hn lv
    obtain_dep ⟨b,hb,cost,tr⟩ := trace i hi V cl ⟨l,hl,sl,small V cl (layer_sub lv)⟩
    refine ⟨b,hb,(row X hX α xa i hi n hn b hb).mpr ⟨O,io,?_⟩,cost,?_⟩
    · intro y
      refine (tr y).trans ⟨fun h => ⟨h.1,((lv y).mp h.2).2⟩,?_⟩
      exact fun h => ⟨h.1,(lv y).mpr ⟨dense.1 y h.1,h.2⟩⟩
    intro near
    exact ((expand_unique Z hw dense cl tr x).mp ((lv x).mpr ⟨xp,near⟩)).2
  refine ⟨α,ha,?_,?_⟩
  · intro i hi n hn
    obtain_dep ⟨O,io,l,hl,sl,_,small,_⟩ := pick X hX i hi
    obtain_dep ⟨b,hb,entry,cost,_⟩ := get i hi n hn O io l hl sl small
    exact ⟨b,hb,entry,cost⟩
  intro i hi
  obtain_dep ⟨O,io,l,hl,sl,op,small,sub⟩ := pick X hX i hi
  obtain_dep ⟨n,hn,near⟩ := op.2 x (sub x xX)
  obtain_dep ⟨b,hb,entry,_,hit⟩ := get i hi n hn O io l hl sl small
  exact ⟨n,hn,b,hb,entry,hit near⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
