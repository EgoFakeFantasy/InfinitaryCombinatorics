import MorassContinuousSeed

/-! # Uniform supply of covering locations in L

The single archive through the successor of κ suffices at all
ordinals in between. At a limit of small layers proper cuts admit
lower controls and continuous comparisons test intermediate seeds
against these controls.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

theoremₛ small_successor (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (all : ∀ x : M.Domain, L_d x) : SmallLimit_d (pairs Z) ω κ θ := by
  obtain ⟨kt,_⟩ := base.next ht
  obtain ⟨C,club,small⟩ := small_layer_club base ht all
  refine ⟨kt,ht.1,?_⟩
  intro x xt
  obtain ⟨b,bt,bc,xb⟩ := (Square.club_iff.mpr club).2.1 _ xt
  exact ⟨b,bt,xb,small _ bc⟩

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate SpanSupply_d / spanSupply_m () in M using I :=
  ⟪∀ ω κ θ, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → hartogs_sat_l(θ,κ) →
    ∃ T A, Formula.satisfies_isTransitive_iff(T) ∧
      (∀ V N D R F, Level_d(A,V,N,D,R,F) ↔ Fine.Node_d(ω,T,V,N,D,R,F)) ∧
      SmallLimit_d(ω,κ,θ) ∧
      ∀ β ∈ θ, κ ∈ β → ∃ U L B W E s p,
        FirstSpan_d(ω,A,κ,β,U,L,B,W,E,s) ∧ Standard_d(ω,U,L,B,s,κ,p) ∧
        (∃ η ∈ θ, Layer_d(ω,η,U,L)) ∧
        (SmallLimit_d(ω,κ,β) →
          (∃ e, e ∈ s) ∧ (∀ e ∈ s, ∃ f ∈ s, rd_entry0_sat_l(e,f,W)) ∧
          ∀ v, Earlier_d(W,s,v) → ∀ q, Finite_d(ω,q) → Incl_d(q,U) →
            ∃ V m, Controls_d(ω,A,κ,β,B,v,q,V,m))⟫

set_predicate ContinuousSeed_d / continuousSeed_m () in M using I :=
  ⟪∀ ω T A κ β U L B W E s p i X, Formula.satisfies_isOmega_iff(ω) →
    Formula.satisfies_isTransitive_iff(T) →
    (∀ V N D R F, Level_d(A,V,N,D,R,F) ↔ Fine.Node_d(ω,T,V,N,D,R,F)) →
    FirstSpan_d(ω,A,κ,β,U,L,B,W,E,s) → SmallLimit_d(ω,κ,β) →
    ω ∈ κ → Formula.satisfies_isLimitOrdinal_iff(κ) →
    Finite_d(ω,p) → i ∈ κ → Hull_d(U,B,s,i,p,p,X) → κ ∈ X →
    CofinalTrace_d(β,X) → VisibleControls_d(ω,A,κ,β,B,W,s,p,X) →
    ∀ j ∈ κ, LowerFixed_d(ω,A,κ,β,X,j) → Fix_d(B,s,κ,p,j)⟫

end

def spanSupply : Sentence := ⟨spanSupply_m,spanSupply_m_freeClosed⟩
def continuousSeed : Sentence := ⟨continuousSeed_m,continuousSeed_m_freeClosed⟩

theoremₛ spanSupply_models (H : M.Models ZFL) : M.SatisfiesSentence spanSupply := by
  let Z := lZF H
  have vl := H.2 _ .constructible
  rw [Structure.satisfiesSentence_iff]
  intro f
  have all := (vl_sat_l (ZF.modelsKP Z) f).mp
    ((Structure.satisfiesSentence_iff M Axioms.vl_axiom).mp vl f)
  apply (spanSupply_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ θ hw wk reg ht
  have base : Base Z ω κ := ⟨js_zfc_l Z vl,hw,wk,reg⟩
  have succ := small_successor base ht all
  obtain ⟨T,N,l⟩ := layer_ex Z ht.1 (ht.1.transitive _ (ht.1.transitive _ succ.1 _ wk))
  obtain ⟨A,arc⟩ := archive_ex l hw
  obtain ⟨D,R,F,d⟩ := arc.row l (.inl rfl)
  have tu := (l.stage hw).2.2.2.sub
  refine ⟨T,A,arc.tr,fun _ _ _ _ _ => arc.read,succ,?_⟩
  intro β bt kb
  obtain ⟨_,ex,_⟩ := succ.smaller arc d tu kb bt
  obtain ⟨U,L,B,W,E,s,h⟩ := first_span arc.hierarchy ex
  obtain ⟨p,std⟩ := h.standard arc.hierarchy (ht.1.mem bt) kb base.lim
  refine ⟨U,L,B,W,E,s,p,h,std,h.below arc succ d tu kb bt,?_⟩
  intro sm
  have open' := h.openCut arc sm.limit kb wk base.lim
  exact ⟨open'.ne,open'.higher,fun _ old _ fq qu => cut_control arc h sm wk fq qu old⟩

theoremₛ spanSupply_derives : Derives ZFL spanSupply :=
  of_models (.zf .extensionality) fun _ => spanSupply_models

theoremₛ spanSupply_in_L_derives : Derives ZF (inL spanSupply) :=
  in_L _ fun _ => spanSupply_models

theoremₛ continuousSeed_models (Z : M.Models ZF) : M.SatisfiesSentence continuousSeed := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (continuousSeed_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω T A κ β U L B W E s p i X hw tr arr loc sm wk kl fp ik h kx co vis j jk test
  have arc : Archive Z ω T A := ⟨hw,tr,fun {_ _ _ _ _} => arr _ _ _ _ _⟩
  exact loc.continuous_seed arc sm wk kl fp ik h kx co vis jk test

theoremₛ continuousSeed_derives : Derives ZF continuousSeed :=
  of_models .extensionality fun _ => continuousSeed_models

theoremₛ continuousSeed_in_L_derives : Derives ZF (inL continuousSeed) :=
  in_L _ fun _ h => continuousSeed_models (lZF h)

end InfinitaryCombinatorics.Jensen.Morass
