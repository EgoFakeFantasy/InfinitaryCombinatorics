import DiamondCollapse
import MorassTerminalHulls
import YesMetaZFC.SetTheory.KP.OrdinalLimit

/-! # A club of collapses for a prescribed test

The ambient level contains all the parameters before its club of
hulls is chosen. The smaller set T, on which the formulas are
evaluated, lies in a visible limit layer strictly inside that level.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Diamond
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

theoremₛ windows (H₀ : M.Models ZFL) (base : Base (lZF H₀) ω κ)
    (t : Layer_d (pairs (lZF H₀)) ω τ T J)
    (kt : M.mem κ T) (st : M.mem S T) (dt : M.mem D T) (p : M.Domain) :
    ∃ C, Oc_club_d κ C ∧ ∀ i, M.mem i C →
      M.mem i κ ∧ M.IsLimitOrdinal i ∧
      ∃ U L X γ V N Y Q R j B H F q α β,
        Window (lZF H₀) ω U L X γ V N Y Q R j T B κ i S H D F ∧
        Layer_d (pairs (lZF H₀)) ω α U L ∧ Layer_d (pairs (lZF H₀)) ω β Q R ∧
        M.mem T U ∧ Few_d (pairs (lZF H₀)) κ Q ∧ Rd_entry_d p q j := by
  let Z := lZF H₀
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => p⟩
  have charts := (clubCharts_sat_l (pairs Z) Z.1 ρ).mp
    ((Structure.satisfiesSentence_iff _ _).mp (clubCharts_models H₀) ρ.free)
  obtain ⟨γ,lim,tg⟩ := kp_ordinal_limit_above_l (ZF.modelsKP Z) (ZF.separates_l Z) base.hw t.ord
  have wt := ((t.stage base.hw).2.2.2 ω).mpr
    ⟨t.tr base.hw _ kt _ base.wk,base.hw.isOrdinal (ZF.modelsKP Z)⟩
  have wg := lim.1.transitive _ tg _ wt
  obtain ⟨r,kr⟩ := (pairs Z).total S D
  obtain ⟨G,pack⟩ := triple_ex Z T p r
  obtainₛ K, pair := ⟪{G,γ}⟫
  obtain ⟨A,U,L,B,W,E,m,ku,src,rows,step⟩ := charts ω κ K base.hw base.wk base.reg
  have node := (rows _ _ _ _ _).mp src
  obtain ⟨α,u⟩ := node.2.1
  have gu := u.tr base.hw _ m _ ((pair _).mpr (.inl rfl))
  have hu := u.tr base.hw _ m _ ((pair _).mpr (.inr rfl))
  obtain ⟨l,fin,data⟩ := label_parameters Z base.hw κ G γ
  obtain ⟨C,c,read,pts⟩ := step l fin (data.sub ku gu hu) ((data _).mpr (.inl rfl))
  refine ⟨C,c,?_⟩
  intro i ic
  obtain ⟨ik,il,_⟩ := (read i).mp ic
  obtain ⟨X,h,_,_,Q,_,R',B',W',E',_,_,j,v,small,_,iso,_,fix,ki,_⟩ := pts _ ic
  obtain ⟨_,d⟩ := ((rows _ _ _ _ _).mp v).2.1
  obtain ⟨⟨β,R,b,a⟩,acc,floor⟩ := layer_chart base.hw node h iso (d.tr base.hw)
  obtain ⟨tx,px,rx⟩ := acc.triple (by decide) (h.2.1.2.1 _ ((data _).mpr (.inr (.inl rfl)))) pack
  obtain ⟨sx,dx⟩ := acc.kpair (by decide) rx kr
  obtain ⟨V,N,Y,vis⟩ := visible_layer base.hw u floor h.1
    (h.2.1.2.1 _ ((data _).mpr (.inr (.inr rfl)))) wg lim
  obtain ⟨B₀,tb⟩ := a.map tx
  obtain ⟨H,sh⟩ := a.map sx
  obtain ⟨F,df⟩ := a.map dx
  obtain ⟨q,pq⟩ := a.map px
  have ctx : Window Z ω U L X γ V N Y Q R j T B₀ κ i S H D F :=
    ⟨vis,a,acc,t.tr base.hw,t.mem vis.layer base.hw tg,tb,kt,st,dt,ki,sh,df,fix⟩
  exact ⟨ik,il,U,L,X,γ,V,N,Y,Q,R,j,B₀,H,F,q,α,β,ctx,u,b,h.1 _ tx,small,pq⟩

theoremₛ Window.trace (ctx : Window Z ω U L X γ V N Y Q R j T B κ i S H D F)
    (sub : M.MemberSubset x κ) (e : Rd_entry_d x y j) : Trace x i y := by
  intro z
  have c := ctx.chart
  constructor
  · intro zy
    obtain ⟨t,tx,b⟩ := c.pre e zy
    have zi := (c.mem b ctx.ki).mp (sub _ tx)
    exact ⟨(c.mem (ctx.fix _ zi) e).mpr zy,zi⟩
  exact fun h => (c.mem (ctx.fix _ h.2) e).mp h.1

theoremₛ Window.guessed (ctx : Window Z ω U L X γ V N Y Q R j T B κ i S H D F)
    (d : Run κ S P D A W) (ik : M.mem i κ) (is' : M.mem i S) (lim : M.IsLimitOrdinal i)
    (l : Layer_d (pairs Z) ω α A W) (u : Layer_d (pairs Z) ω β U L)
    (dst : Layer_d (pairs Z) ω δ Q R) (at' : M.mem A T) (tu : M.mem T U)
    (cover : ∀ q, Bad_d i S D q → M.mem q A)
    (h : First_d A W κ S D p) (pq : Rd_entry_d p q j) : False := by
  have c := ctx.chart
  have au := c.tr _ tu _ at'
  have gr := l.grows u c.hw (l.strict u c.hw au)
  have low := ctx.first d lim.1 gr (ctx.tt _ at') h pq
  obtain ⟨v,first⟩ := first_ex Z (l.well c.hw)
    ⟨q,cover _ low.2.1,low.2.1⟩
  obtain rfl := first.compare c.hw l dst low
  obtain ⟨x,C,k,xk,club,miss⟩ := bad_iff.mp h.2.1
  obtain ⟨xx,cx⟩ := ctx.access.kpair (by decide) (c.src pq) k
  obtain ⟨y,xy⟩ := c.map xx
  obtain ⟨E,ce⟩ := c.map cx
  have kp := (c.kpair ctx.access (by decide) pq xy ce).mp k
  obtain ⟨y',E',k',_,small,_⟩ := bad_iff.mp low.2.1
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M kp k'
  have ic := club.mem_of_limit_subset_l lim ik (fun b bi => by
    obtain ⟨a,ae,ba⟩ := small.2 _ bi
    obtain ⟨ac,ai⟩ := (ctx.trace club.1.1 ce _).mp ae
    exact ⟨a,ai,ba,ac⟩)
  have e := d.first _ ik _ first _ _ kp
  exact miss (hit_iff.mpr ⟨i,ic,is',y,e,(agrees_iff (d.sub _ _ e)).mpr (ctx.trace xk xy)⟩)


end InfinitaryCombinatorics.Jensen.Diamond
