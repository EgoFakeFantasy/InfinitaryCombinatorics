import MorassTwoUpperWidth

/-! # Simultaneous continuation through a continuous limit

The input stops just before a nonzero limit H of upper rows.
Their endpoints are cofinal in the height θ of the lower diagram.
Append both rows inside the given model. All old cells are preserved,
the lower registry is the direct union, and the upper registry
contains exactly selected prolongations of earlier arrows.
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


set_predicate DirectLower_d / morassTwoDirectLower_m (D θ E) in M :=
  ⟪∃ w A, Append_d(D,θ,E,w,A) ∧ (∀ i f, rd_entry0_sat_l(i,f,A) ↔ OldMap_d(D,θ,i,f))⟫

set_predicate Ends_d / morassTwoEnds_m (E U H T) in M :=
  ⟪(∀ i g, Leg_d(T,i,H,g) → ∃ j ∈ H, ∃ a A f,
      Cell_d(U,i,a,A) ∧ Leg_d(U,i,j,f) ∧ Prolong_d(E,a,f,g)) ∧
    (∀ j ∈ H, ∀ i a A f, Cell_d(U,i,a,A) → Leg_d(U,i,j,f) →
      ∃ g, Leg_d(T,i,H,g) ∧ Prolong_d(E,a,f,g))⟫

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate OpenTower_d / morassTwoOpenTower_m (κ D θ U H) in M using I :=
  ⟪H ∈ κ ∧ Formula.satisfies_isLimitOrdinal_iff(H) ∧
    θ ∈ κ ∧ Formula.satisfies_isLimitOrdinal_iff(θ) ∧
    Diagram_d(D,θ) ∧ NarrowLevels_d(D,θ,κ) ∧ Stages_d(D,U,H) ∧
    Spans_d(D,U,H) ∧ CofinalRows_d(U,H,θ) ∧ ∀ j ∈ H, Light_d(κ,U,j)⟫

set_predicate Continuous_d / morassTwoContinuous_m (κ D θ U H E N T L) in M using I :=
  ⟪DirectLower_d(D,θ,E) ∧ (∃ F, Append_d(U,H,T,θ,F)) ∧ Ends_d(E,U,H,T) ∧
    Spans_d(E,T,L) ∧ Tower_d(κ,E,N,T,L,H,θ)⟫

set_predicate ContinuousLaw_d / morassTwoContinuousLaw_m () in M using I :=
  ⟪∀ ω κ D θ U H, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → OpenTower_d(κ,D,θ,U,H) →
    ∃ E N T L, Continuous_d(κ,D,θ,U,H,E,N,T,L)⟫

end

theoremₛ DirectLower_d.copy (p : DirectLower_d D θ E) (Z : M.Models ZF)
    (ot : M.IsOrdinal θ) : LowerCopy Z D E θ := by
  obtain ⟨_,_,a,_⟩ := p
  exact ⟨ot,a.1⟩

theoremₛ DirectLower_d.old (p : DirectLower_d D θ E) (Z : M.Models ZF)
    (ot : M.IsOrdinal θ) (e : Map_d E i θ f) : OldMap_d E θ i f := by
  have cp := p.copy Z ot
  obtain ⟨_,_,a,q⟩ := p
  obtain ⟨_,_,_,cell,r⟩ := e
  obtain ⟨j,jt,l⟩ := (q _ _).mp (((a.2 _ _).mp cell).2 ▸ r)
  exact ⟨j,jt,cp.leg jt l⟩

theoremₛ lower_union (base : Base Z ω κ) (lim : M.IsLimitOrdinal θ) (tk : M.mem θ κ)
    (st : Stage Z D θ) (n : NarrowLevels_d D θ κ) (nt : M.SuccessorOf N θ) :
    ∃ E, DirectLower_d D θ E ∧ Stage Z E N ∧ NarrowLevels_d E N κ := by
  have l : Limit Z D θ := ⟨st,lim⟩
  obtain ⟨w,wk,row⟩ := l.union_width base tk n (Initial.inclusions st)
  obtain ⟨A,read⟩ := row.registry
  obtain ⟨E,add⟩ := append_row Z D θ w A
  exact ⟨E,⟨w,A,add,read⟩,add.stage st (row.at_registry read).1 nt,
    UpperAppend.narrow Z add nt n wk⟩

theoremₛ DirectUpper.ends (ctx : DirectUpper Z D N U H θ W K C)
    (read : ∀ i g, Rd_entry_d i g F ↔ DirectMap_d D U K C H θ i g)
    (add : Append_d U H T θ F) : Ends_d D U H T := by
  constructor
  · intro i g leg
    have d := (ctx.incoming read add).mp leg
    obtain ⟨a,A,c⟩ := ctx.old.1.cell (ctx.idx d)
    obtain ⟨j,jh,f,p,q⟩ := ctx.origin c d
    exact ⟨j,jh,a,A,f,c,p,q⟩
  intro j jh i a A f c leg
  obtain ⟨g,r,q⟩ := ctx.extend jh c leg
  exact ⟨g,(ctx.incoming read add).mpr r,q⟩

theoremₛ OpenTower_d.close_at (p : OpenTower_d (pairs Z) κ D θ U H)
    (base : Base Z ω κ) (nt : M.SuccessorOf N θ) (lh : M.SuccessorOf L H) :
    ∃ E T, Continuous_d (pairs Z) κ D θ U H E N T L := by
  obtain ⟨hk,lim,tk,lt,d,n,s,sp,cof,light⟩ := p
  obtain ⟨E,low,st,narrow⟩ := lower_union base lt tk ⟨lt.1,d⟩ n nt
  have cp := low.copy Z lt.1
  obtain ⟨W,K,bound⟩ := space Z E N
  obtain ⟨C,sel⟩ := ZFC.selector_l base.choice (pairs Z) K
  have ctx : DirectUpper Z E N U H θ W K C :=
    ⟨st,nt.predecessor_mem,lim,cp.stages lim.1 cof.1 s,cp.spans lim.1 cof.1 sp,cof,
      fun e => low.old Z lt.1 e,bound,sel⟩
  obtain ⟨F,read⟩ := ctx.registry
  obtain ⟨T,add⟩ := append_row Z U H θ F
  have below : NarrowLevels_d U H N :=
    fun _ jh _ _ c => st.ord.transitive _ ctx.tn _ (ctx.small jh c)
  exact ⟨E,T,low,⟨F,add⟩,ctx.ends read add,ctx.spans_new read add lh,tk,nt,st.diag,narrow,
    KP.successor_isOrdinal (ZF.modelsKP Z) lim.1 lh,lh,ctx.stages read add lh,
    ⟨F,add.last⟩,UpperAppend.narrow Z add lh below ctx.tn,ctx.lights base hk light read add lh⟩

theoremₛ OpenTower_d.close (p : OpenTower_d (pairs Z) κ D θ U H) (base : Base Z ω κ) :
    ∃ E N T L, Continuous_d (pairs Z) κ D θ U H E N T L := by
  obtain ⟨N,_,nt⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) (base.ord.mem p.2.2.1)
  obtain ⟨L,_,lh⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) p.2.1.1
  obtain ⟨E,T,q⟩ := p.close_at base nt lh
  exact ⟨E,N,T,L,q⟩

def continuous : Sentence := ⟨morassTwoContinuousLaw_m,morassTwoContinuousLaw_m_freeClosed⟩

theoremₛ continuous_models (h : M.Models ZFC) : M.SatisfiesSentence continuous := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoContinuousLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ D θ U H hw wk reg p
  exact p.close (show Base Z ω κ from ⟨h,hw,wk,reg⟩)

theoremₛ continuous_derives : Derives ZFC continuous :=
  of_models (.zf .extensionality) fun _ => continuous_models

theoremₛ continuous_in_L_derives : Derives ZF (inL continuous) :=
  in_L _ fun _ h => continuous_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.MorassTwo
