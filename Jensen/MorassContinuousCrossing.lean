import MorassContinuousSample

/-! # The continuous endpoint law

A hypothetical failure of an exact bound involves only two
additional parameters, the bound and a larger visible ordinal.
Compress them together with the failure and use the lower test.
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

namespace ContinuousRun
variable (run : ContinuousRun Z ω T A κ β U L B W E s p i X a Y)
include run

theoremₛ exact_bounds (test : Sample_d (pairs Z) ω κ U W s Y v q)
    (g : Hull_d U B v κ q q G) (k : Hull_d U B v a q q K) :
    ExactCaps_d β Y G K := by
  intro b bb by' cap z zb zg
  obtain ⟨u,ub,bu,zu⟩ := higher Z run.sm.limit bb zb
  obtain ⟨c,cb,cx,uc⟩ := run.dense.cofinal _ ub
  have inc := (run.sm.2.1.mem cb).transitive _ uc
  have cy := run.toEnlargement.sub _ cx
  obtainₛ n, one := ⟪{b}⟫
  obtainₛ d, add := ⟪n ∪ {c}⟫
  have hw := run.arc.hw
  have fin := (tiny_single Z hw b).finite (fun _ m => (one _).mp m)
  have dy : M.MemberSubset d Y := fun _ m =>
    ((add _).mp m).elim (fun l => ((one _).mp l).symm ▸ by') (fun e => e.symm ▸ cy)
  obtain ⟨_,_,_,_,_,iso,hp,hq,r,read⟩ :=
    run.sample test g k (ZF.finite_insert_l (pairs Z) Z hw fin add) dy
  obtain ⟨b',bm,f⟩ := read b ((add _).mpr (.inl ((one _).mpr rfl)))
  obtain ⟨c',cm,h⟩ := read c ((add _).mpr (.inr rfl))
  have cb' := (iso.member _ _ _ _ f h).mp (inc _ bu)
  obtain ⟨y,yp,e⟩ := hp.1 _ zg
  apply (iso.member _ _ _ _ e f).mpr
  refine r.2 c' (iso.function.bound_l h).2 cm b' cb' bm ?_ y
    ((iso.member _ _ _ _ e h).mp (inc _ zu)) yp
  intro t tc tq
  obtain ⟨x,xk,xt⟩ := hq.2 _ tq
  have xc := (iso.member _ _ _ _ xt h).mpr tc
  exact (iso.member _ _ _ _ xt f).mp (cap _ (run.sm.2.1.transitive _ cb _ xc) xk)

theoremₛ reflect : CutReflection_d (pairs Z) ω κ β U B W s Y a := by
  intro v q test G K g k
  have big := run.toEnlargement
  obtain ⟨b,bb,bx,bound⟩ := big.bound (test.1.earlier big.src.ord) test.2.1 test.2.2.2.1 g
  obtain ⟨_,_,_,_,_,iso,hp,hq,r,_⟩ := run.sample test g k test.2.1 test.2.2.2.1
  exact ⟨⟨b,bb,big.sub _ bx,bound⟩,run.exact_bounds test g k,
    r.1.pull_copy Z iso hp hq⟩

theoremₛ crossing : Crossing_d (pairs Z) ω A κ β a Y := by
  have big := run.toEnlargement
  obtain ⟨e,es,on'⟩ := big.cmp.2.2.2.1
  exact ⟨run.branches,_,_,_,_,_,_,_,run.loc,run.std,run.hull,big.ky,run.fixed,
    ⟨e,es,on'.mono big.sub⟩,run.reflect⟩

end ContinuousRun

theoremₛ Crossing_d.continuous (h : Crossing_d (pairs Z) ω A κ β i X)
    (arc : Archive Z ω T A) (sm : SmallLimit_d (pairs Z) ω κ β)
    (wk : M.mem ω κ) (kl : M.IsLimitOrdinal κ) (ik : M.mem i κ)
    (ia : M.MemberSubset i a) (ak : M.mem a κ)
    (dense : FrequentBelow_d (pairs Z) ω A κ β X a) :
    ∃ Y, M.MemberSubset X Y ∧ Crossing_d (pairs Z) ω A κ β a Y := by
  obtain ⟨U,L,B,W,E,s,p,l,d,g⟩ := h.2
  have reach := l.reach arc sm wk d.1.1 ik g.1 g.2.1 dense.cofinal
  have op := l.openCut arc sm.limit sm.1 wk kl
  have src := (arc.good l.1).toBasis.cut l.2.2.2.1.1
  have sub := kl.1.transitive _ ak
  have pu := d.1.2.2.1.2.1
  obtain ⟨Y,y⟩ := src.hull (sub_comp sub d.1.2.2.1.1) pu pu
  have run : ContinuousRun Z ω T A κ β U L B W E s p i X a Y :=
    ⟨⟨arc,sm,wk,kl,l,d,h,ik,reach,op,ia,sub,y⟩,ak,dense⟩
  exact ⟨Y,run.toEnlargement.sub,run.crossing⟩

end InfinitaryCombinatorics.Jensen.Morass
