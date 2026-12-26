import MorassTwoSpine

/-! # Discontinuity in every high extension

The obstruction uses only equality of the earlier endpoints.
Even changing the lower diagram and the upper arrows cannot make
an eventually continuous sequence of endpoints work. The statement
about a full system does not require a normalized first upper row.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}


set_predicate SameEnds_d / morassTwoSameEnds_m (κ U V) in M :=
  ⟪∀ j ∈ κ, ∀ a A b B, Cell_d(U,j,a,A) → Cell_d(V,j,b,B) → Same_d(a,b)⟫

set_predicate EventuallyDirect_d / morassTwoEventuallyDirect_m (κ V) in M :=
  ⟪Table_d(V,κ) ∧ ∃ j ∈ κ, ∀ i ∈ κ, j ∈ i → Formula.satisfies_isLimitOrdinal_iff(i) →
    ∀ a A, Cell_d(V,i,a,A) → CofinalRows_d(V,i,a)⟫

theoremₛ Spine_d.no_eventually_direct (s : Spine_d D U κ K Q) (Z : M.Models ZF)
    (ok : M.IsOrdinal κ) (tab : Table_d U κ)
    (v : EventuallyDirect_d κ V) : ¬ SameEnds_d κ U V := by
  intro eq
  obtain ⟨vt,j,jk,tail⟩ := v
  obtain ⟨i,m,ji⟩ := s.1.2 _ jk
  obtain ⟨p,_⟩ := s.2.1 _ m
  have ik := p.1
  obtain ⟨a,A,ci⟩ := tab.cell ik
  obtain ⟨b,B,vi⟩ := vt.cell ik
  obtain rfl := eq _ ik _ _ _ _ ci vi
  obtain ⟨k,ki,c,C,ck,ic⟩ := (tail _ ik ji p.2.1 _ _ vi).2 _ (p.2.2.2 _ _ ci)
  have kk := ok.transitive _ ik _ ki
  obtain ⟨d,F,uk⟩ := tab.cell kk
  obtain rfl := eq _ kk _ _ _ _ uk ck
  exact KP.mem_irrefl_d (ZF.modelsKP Z) i
    (p.2.1.1.transitive _ (p.2.2.1.1 _ ki _ _ uk) _ ic)

theoremₛ TowerExtension_d.eventually_direct
    (p : TowerExtension_d (pairs Z) κ P D U j E V) (jk : M.mem j κ) :
    EventuallyDirect_d κ V :=
  ⟨p.1.2.2.1.1,j,jk,fun _ ik ji lim _ _ ci => ((p.2.2 _ ik ji _ _ ci).2 lim).1⟩

theoremₛ HighRow.not_direct (ctx : HighRow Z ω κ D N U H θ C)
    (v : EventuallyDirect_d κ V) : ¬ SameEnds_d κ U V := by
  obtain ⟨_,_,s⟩ := ctx.spine
  exact s.no_eventually_direct Z ctx.base.ord
    ⟨fun _ ik => ctx.diagram.stages.1.cell (ctx.down ik),
      fun _ ik => ctx.diagram.stages.1.2 _ (ctx.down ik)⟩ v

theoremₛ System_d.spine (sys : System_d (pairs Z) κ θ μ D U)
    (base : Base Z ω κ) (kt : M.mem κ θ) (ot : M.IsOrdinal θ) :
    ∃ K Q, Spine_d D U κ K Q := by
  obtain ⟨⟨⟨N,ns,d⟩,_⟩,_,⟨H,hs,s⟩,up,_,C,c⟩ := sys
  have oh := KP.successor_isOrdinal (ZF.modelsKP Z) base.ord hs
  have on' := KP.successor_isOrdinal (ZF.modelsKP Z) ot ns
  have kh := hs.predecessor_mem
  have kn := on'.transitive _ ns.predecessor_mem _ kt
  have bound : NarrowLevels_d U H N := by
    intro j jh b B cb
    rcases pred_cases Z hs jh with rfl|jk
    · exact (s.1.eq kh c cb).1 ▸ ns.predecessor_mem
    exact on'.transitive _ kn _ (up _ jk _ _ cb)
  exact HighRow.spine (show HighRow Z ω κ D N U H θ C from
    ⟨base,⟨⟨on',d⟩,oh,s,bound⟩,kh,c,kt,up⟩)

variable (I : kpair_convention_l.Interpretation M) in
set_predicate SpineLaw_d / morassTwoSpineLaw_m () in M using I :=
  ⟪∀ ω κ, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) →
    (∀ D N U H θ C, Formula.satisfies_isOrdinal_iff(N) → Diagram_d(D,N) →
      Formula.satisfies_isOrdinal_iff(H) → Stages_d(D,U,H) → NarrowLevels_d(U,H,N) →
      κ ∈ H → Cell_d(U,κ,θ,C) → κ ∈ θ → Low_d(κ,U) →
      (∃ K Q, Spine_d(D,U,κ,K,Q)) ∧
      ∀ V, EventuallyDirect_d(κ,V) → ¬ SameEnds_d(κ,U,V)) ∧
    ∀ θ μ D U, κ ∈ θ → Formula.satisfies_isOrdinal_iff(θ) →
      System_d(κ,θ,μ,D,U) → ∃ K Q, Spine_d(D,U,κ,K,Q)⟫

def spineLaw : Sentence := ⟨morassTwoSpineLaw_m,morassTwoSpineLaw_m_freeClosed⟩

theoremₛ spineLaw_models (h : M.Models ZFC) : M.SatisfiesSentence spineLaw := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoSpineLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ hw wk reg
  have base : Base Z ω κ := ⟨h,hw,wk,reg⟩
  refine ⟨?_,fun _ _ _ _ kt ot sys => sys.spine base kt ot⟩
  intro D N U H θ C o d oh s n kh c kt low
  have ctx : HighRow Z ω κ D N U H θ C := ⟨base,⟨⟨o,d⟩,oh,s,n⟩,kh,c,kt,low⟩
  exact ⟨ctx.spine,fun _ => ctx.not_direct⟩

theoremₛ spineLaw_derives : Derives ZFC spineLaw :=
  of_models (.zf .extensionality) fun _ => spineLaw_models

theoremₛ spineLaw_in_L_derives : Derives ZF (inL spineLaw) :=
  in_L _ fun _ h => spineLaw_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.MorassTwo
