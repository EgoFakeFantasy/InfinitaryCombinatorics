import Formalizations.UniversalNull.FibrePair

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
open RandomInput Forest
variable {Γ : M.Domain → Prop}
variable (sys : Fibres M B R B D S) (hd : M.mem d D)
    (rel : ∀ x y, ent x y V ↔ M.mem x d ∧ M.mem y d ∧ ent x y R)
local_alias "Mid" => extension_l M zf d V d Γ
open Prefix
variable (ord : Cond_order_d M d V d) (gmid : Generic_d M d V d Γ) (gp : Γ p)
    (names : FactorNames_d M d V A F t) (step : Two_step_d M d V d p A F U C K)
    (dst : Cond_order_d M C K C)
    (bk : Book_d M w P T) (sr : M.SuccessorOf r j) (flags : Flags pairs w T j W Γ)
    (hi : M.mem i j) (jr : M.mem j r) (hr : M.mem r w) (hk : M.mem k w)
local_alias "zm" => preserves_zfc_l ord Z gmid
local_alias "second" => Second_generic_d M zf d V d Γ

include hw py ord gmid gp names step dst bk sr flags hi jr hr hk in
theoremₛ fibre_point (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (ck : Check_d M p w L) :
    ∃ Ψ, Generic_d M C K C Ψ ∧ First_generic_d M d V Ψ = Γ ∧
      ∀ {N : Structure.{u}} (zn : N.Models ZFC) (j : M.Domain → N.Domain),
      Miso_over_d (extension_l M zf C K C Ψ) N (Gval_d M C K C Ψ) (fun x a => j x = a) →
      ∀ P', N.IsPowerSetOf P' (j w) →
      ∃ x y, N.mem x P' ∧ N.mem y P' ∧ Unary_d (pairing zn) (j w) (j k) x y ∧
        RectangleHits M N j w P d V p A L Ψ y ∧
        ∀ b, M.mem b T → Flag M W Γ b → ¬InTree_d N (j w) (j b) x := by
  obtain_dep ⟨Ψ,gen,first,ι,D',V',c,chk,va,vf,gc,pick⟩ := fibre_pair Z hw py ord gmid gp
    names step dst bk sr flags hi jr hr hk enum onto
  refine ⟨Ψ,gen,first,?_⟩
  intro N zn j iso P' power
  have data := factor_bridge Z ord names step dst gen j enum onto iso
  rw [first] at data
  obtain_dep ⟨e,ce,old,ei,Q,H',vq,vh,g₂,θ,ti,ta,over,G',read⟩ := data
  have eq : e = ι := by
    funext x
    obtain_dep ⟨s,cs,_⟩ := zf_check_l M zf step.base x
    exact qval_unique_l (ce x s cs) (chk x s cs)
  subst e
  have eqQ := qval_unique_l vq va
  have eqH := qval_unique_l vh vf
  subst Q H'
  obtain_dep ⟨X',vt⟩ := name_value_l (R := V) (z := d) (U := Γ) names.2.2.1
  obtain_dep ⟨ω,hω,random,_⟩ := read_random Z ord names gmid step.base gp va vf vt
  have nat := image_omega_kp_l ι ei old zf (ZF.modelsKP (ZFC.models_zf_l zm)) hw
  have eqω := (zm).1.eq_of_same_members ω (ι w) (fun x => ⟨hω.2 _ nat.1 x,nat.2 _ hω.1 x⟩)
  subst ω
  obtain_dep ⟨y,sy,point⟩ := random_tree_point zm zn θ ti ta nat random g₂ read
  have hit : InTree_d N (θ (ι w)) (θ c) y :=
    through_tree θ ti ta (point c gc) (fun x hx _ _ => ⟨x,hx,agree_self _ _⟩)
  obtain_dep ⟨x,hx,un,avoid⟩ := pick zn θ ti ta P' (by rw [over]; exact power) y hit
  rw [over,over] at un
  refine ⟨x,y,hx,(power y).mpr ((over w) ▸ sy),un,?_,?_⟩
  · intro a q s U' u' ga aq _ cu rect
    obtain ⟨su,hq,_⟩ := (two_step_mem_l step aq).mp (gen.proper a ga).1
    have gq : Γ q := by
      rw [← first]
      exact ⟨hq.1,a,q,s,ga,aq,ord.refl q hq.1⟩
    have ns : Name_d M d s := ⟨U,su,step.closed⟩
    obtain_dep ⟨s',vs⟩ := name_value_l (R := V) (z := d) (U := Γ) ns
    have good := (rect_truth Z ord gmid va (chk w L ck) (chk U' u' cu) vs).mp ⟨q,gq,rect⟩
    have gs : second Ψ D' V' s' :=
      ⟨good.1,a,q,s,s',ga,aq,vs,random.2.2.1.refl s' good.1⟩
    rw [←over w,←over U']
    exact through_tree θ ti ta (point s' gs) good.2
  intro b hb yes
  rw [←over w,←over b]
  exact avoid _ hb yes

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
