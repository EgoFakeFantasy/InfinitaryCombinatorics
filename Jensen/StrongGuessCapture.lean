import StrongGuessReplies
import StrongGuessCapacity

/-! # Capturing the simultaneous codes on one long subrow -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.StrongGuessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open InfinitaryCombinatorics.Jensen.Square
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν ρ a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}


set_predicate Ready_d / readyGuess_m (κ V Q W G C x l) in M :=
  ⟪∃ y w, Step_d(C,x,y) ∧ Replies_d(κ,Q,W,G,x,y,w) ∧ Slot_d(V,y,w,l)⟫

theoremₛ Slots.capture (slots : Slots Z κ θ V) (ctx : Context Z ω κ θ)
    (l : M.IsLimitOrdinal z) (c : Oc_club_d z C) (sub : M.MemberSubset C θ)
    (rich : Rich_d (pairs Z) κ δ z C)
    (closed : ∀ y, M.mem y C → ∀ x, M.mem x y → ∃ w, Replies_d κ Q W G x y w) :
    ∃ j A, M.mem j κ ∧ M.MemberSubset A C ∧ Oc_acc_d A z ∧ Long_d (pairs Z) δ A ∧
      ∀ x, M.mem x A → ∃ y w, Step_d C x y ∧ Replies_d κ Q W G x y w ∧ Pool_d V j y w := by
  let I := pairs Z
  let φ : BinarySchema 6 := {code := closedₛ readyGuess_m (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  let ρ : Env M 6 := (⟨fun _ => κ,fun _ => κ⟩ : Env M 1)
    |>.push V |>.push Q |>.push W |>.push G |>.push C
  have read x i : φ.denote ρ x i ↔ Ready_d κ V Q W G C x i := readₛ readyGuess_sat_l Z.1 ..
  have total (x) (m : M.mem x C) : ∃ i, M.mem i κ ∧ φ.denote ρ x i := by
    obtain ⟨y,s⟩ := next_step Z (club_iff.mpr c) m
    obtain ⟨w,h⟩ := closed y s.2.1 x s.2.2.1
    obtain ⟨f,e⟩ := slots.get y (sub _ s.2.1)
    obtain ⟨i,b,g⟩ := (slots.inj e).1.2.2 w h.1
    exact ⟨i,b,(read x i).mpr ⟨y,w,s,h,f,e,g⟩⟩
  obtain ⟨f,fn,pick⟩ := ZFC.uniformize_formula_l I ctx.choice φ ρ total
  obtain ⟨j,A,k,u,p,h,b⟩ := rich.select ctx l c fn
  refine ⟨j,A,k,u,p,h,?_⟩
  intro x m
  obtain ⟨i,n,e⟩ := b x m
  obtain ⟨y,w,s,d,a⟩ := (read x i).mp (pick x i e)
  exact ⟨y,w,s,d,i,n,a⟩

theoremₛ Replies_d.correct (h : Replies_d κ Q W G x y w)
    (o : M.IsOrdinal θ) (m : M.mem y θ) (p : Rd_triple_d a x y w)
    (jk : M.mem j κ) (tk : M.mem t κ) (s : Scheduled_d W G j t T D) :
    Correct_d κ θ Q j t T a :=
  ⟨x,y,w,p,fun i k => (h.2 _ jk _ tk _ _ s i k).imp fun _ v =>
    ⟨o.transitive _ m _ v.1,v.2.1,v.2.2.1,v.2.2.2,v.1⟩⟩

theoremₛ Replies_d.remaining (h : Replies_d κ Q W G x y w)
    (ctx : Context Z ω κ θ) (counter : Counters Z κ θ F H δ V Q U W)
    (pr : Program Z κ θ U Q W G)
    (e : Rd_entry_d j Y G) (d : Rd_entry_d t K Y)
    (m : M.mem y θ) (aU : M.mem a U) (p : Rd_triple_d a x y w) : M.mem a K := by
  obtain ⟨_,rule,run⟩ := pr.read e
  refine (run.read d _).mpr ⟨aU,?_⟩
  intro i A _ k
  have ik := run.key k
  obtain ⟨T,D,s⟩ := counter.get j i A (pr.key e) ik (run.sub k)
  exact (rule _ ik _ (run.sub k) _ _ s _ aU).mpr
    (h.correct ctx.ht.1 m p (pr.key e) ik ⟨Y,A,e,k,s⟩)

theoremₛ Trial_d.marked (trial : Trial_d κ θ V Q j t K P)
    (ctx : Context Z ω κ θ) (counter : Counters Z κ θ F H δ V Q U W)
    (pr : Program Z κ θ U Q W G) (box : Box θ θ θ U)
    (e : Rd_entry_d j Y G) (d : Rd_entry_d t K Y)
    (sub : M.MemberSubset C θ) (marks : Mark_d P C A) (step : Step_d C x y)
    (h : Replies_d κ Q W G x y w) (pool : Pool_d V j y w) : M.mem x A := by
  have yt := sub _ step.2.1
  have xt := sub _ step.1
  obtain ⟨a,p⟩ := triple Z x y w
  have au := (box a).mpr ⟨x,xt,y,yt,w,ctx.ht.1.transitive _ yt _ h.1,p⟩
  have ak := h.remaining ctx counter pr e d yt au p
  obtain ⟨_,_,run⟩ := pr.read e
  obtain ⟨T,D,s⟩ := pr.test counter (pr.key e) (run.key d)
  obtain ⟨v,k,b,_⟩ := h.2 _ (pr.key e) _ (run.key d) T D s ω ctx.wk
  have vt := ctx.ht.1.transitive _ yt _ k
  exact (marks x).mpr ⟨step.1,y,step,ω,v,(trial _ _ _ _).mpr
    ⟨xt,yt,ctx.wk,vt,w,pool,⟨a,ak,p⟩,b⟩⟩

end InfinitaryCombinatorics.Jensen.StrongGuessing
