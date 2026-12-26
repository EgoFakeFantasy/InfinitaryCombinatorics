import StrongGuessCapture
import StrongGuessCommon

/-! # Solving one piece simultaneously for every target

Guess the common club once. On the selected row choose a capacity
capturing the codes of a long cofinal subrow. The keys of that row
at this capacity form a small set, so there is a stage at which
none of its remaining keys is removed. At that stage every offer
is correct, and the intended words are still present. This refutes
the very counterexample selected for the trial.
-/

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


theoremₛ Program.contradiction (pr : Program Z κ θ U Q W G)
    (ctx : Context Z ω κ θ) (counter : Counters Z κ θ F H δ V Q U W)
    (book : Book Z κ θ B Q) (slots : Slots Z κ θ V) (box : Box θ θ θ U)
    (rows : Rows Z κ θ S F) (cap : Captures_d (pairs Z) κ θ F H δ) : False := by
  let I := pairs Z
  obtain ⟨D,d,common⟩ := pr.common ctx counter
  obtain ⟨E,e,closed⟩ := pr.closure ctx counter book
  obtain ⟨L,l,inter⟩ := oc_inter_club_l I Z ctx.hw ctx.top.wk ctx.top.reg d e
  obtain ⟨z,C,h,f,sub,rich⟩ := cap L l
  have ct : M.MemberSubset C θ := fun _ m => l.1.1 _ (sub _ m)
  obtain ⟨j,A,jk,ac,co,long,ready⟩ := slots.capture ctx (rows.lim f) (rows.club f)
    ct rich (fun _ m => closed _ ((inter _).mp (sub _ m)).2)
  obtain ⟨Y,b⟩ := pr.get j jk
  obtain ⟨R,rule,run⟩ := pr.read b
  obtainₛ X, keys := ⟪a ∈ U | Key_d(V,j,C,a)⟫
  have small := slots.small ctx ct jk rich.1 (fun a m => ((keys a).mp m).2)
  obtain ⟨t,K,k,stop⟩ := run.stable ctx.choice ctx.kc small
  have tk := run.key k
  obtain ⟨T,J,test⟩ := counter.get j t K jk tk (run.sub k)
  have sched : Scheduled_d W G j t T J := ⟨Y,K,b,k,test⟩
  obtain ⟨_,P,trial,reject⟩ := counter.fail test
  obtain ⟨N,marks⟩ := mark_exists Z P C
  have an : M.MemberSubset A N := by
    intro x m
    obtain ⟨y,w,s,word,pool⟩ := ready x m
    exact trial.marked ctx counter pr box b k ct marks s word pool
  have nz : M.MemberSubset N z :=
    fun _ m => (rows.club f).1.1 _ (((marks _).mp m).1)
  have inc : M.MemberSubset C J :=
    fun _ m => common _ _ _ _ jk tk sched _ ((inter _).mp (sub _ m)).1
  apply reject
  refine ⟨z,C,N,h,f,inc,marks,acc_mono an co,long.mono (rows.ord f) an nz,
    trial.good book ?_⟩
  intro a ak key
  have au := run.sub k _ ak
  exact (rule _ tk _ (run.sub k) _ _ test a au).mp (stop a ((keys _).mpr ⟨au,key⟩) ak)

theoremₛ localize (ctx : Context Z ω κ θ) (rows : Rows Z κ θ S F)
    (book : Book Z κ θ B Q) (slots : Slots Z κ θ V)
    (cap : Captures_d (pairs Z) κ θ F H δ) :
    ∃ P, Solves_d (pairs Z) κ θ F H δ P := by
  apply Classical.byContradiction
  intro no
  obtain ⟨U,box⟩ := box_exists Z θ θ θ
  obtain ⟨_,counter⟩ := counterexamples ctx V Q U no
  obtain ⟨_,pr⟩ := program ctx counter
  exact pr.contradiction ctx counter book slots box rows cap

end InfinitaryCombinatorics.Jensen.StrongGuessing
