import MorassFullBounds
import MorassGraphCollapse

/-! # An earlier table at the collapsed height

The coordinates of the graphs are all below the fixed height.
Thus every graph occurring in the hull is fixed pointwise. The
full schedule in the collapsed carrier still has unbounded fixed
points, which puts it strictly before the first loss.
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

theoremₛ InjectionTable_d.restrict_image (tab : InjectionTable_d (pairs Z) κ θ J)
    (c : Chart Z ω U L X V N j) (a : Access Z U L X 8)
    (fix : FixedBy_d j β) (o : M.IsOrdinal β) (kb : M.mem κ β)
    (bt : M.MemberSubset β θ) (e : Rd_entry_d J G j) :
    InjectionTable_d (pairs Z) κ β G := by
  intro t tb
  have tt := fix _ tb
  have read := tab t (bt _ tb)
  constructor
  · obtain ⟨f,h⟩ := read.1
    obtain ⟨u,ux,d⟩ := a.right (by decide) (c.src e) (c.src tt) h
    obtain ⟨v,g⟩ := c.map ux
    exact ⟨v,(c.entry a (by decide) e g tt).mp d⟩
  rintro v ⟨w,k,m⟩
  have vv := (k.mem_l M c.vt (c.vt _ (c.tar e) _ m)).1
  obtain ⟨u,g⟩ := c.back vv
  have f := read.2 u ((c.entry a (by decide) e g tt).mpr ⟨w,k,m⟩)
  obtain rfl := fixed_graph c a fix g (fn0_of_function_l (ZF.modelsKP Z) f.1)
    (o.transitive _ tb) (o.transitive _ kb)
  exact f

theoremₛ InjectionTable_d.loss_below (tab : InjectionTable_d (pairs Z) κ θ J)
    (arc : Archive Z ω T A) (l : Level_d A U L B W E)
    (ju : M.mem J U) (tu : M.MemberSubset θ U)
    (bt : M.mem β θ) (o : M.IsOrdinal β) (kb : M.mem κ β) :
    Break_d (pairs Z) ω U B E β := by
  have good := arc.good l
  have read := (arc.read.mp l).2.2.2.2.reads arc.hw good.tr good.well
  obtainₛ r, one := ⟪{J}⟫
  obtainₛ q, ins := ⟪r ∪ {β}⟫
  have jq := (ins J).mpr (.inl ((one J).mpr rfl))
  have bq := (ins β).mpr (.inr rfl)
  have fr := (tiny_single Z arc.hw J).finite (fun x m => (one x).mp m)
  have qu : M.MemberSubset q U := fun t m => ((ins _).mp m).elim
    (fun h => ((one t).mp h).symm ▸ ju) (fun e => e.symm ▸ tu _ bt)
  refine ⟨q,κ,ZF.finite_insert_l (pairs Z) Z arc.hw fr ins,qu,kb,?_⟩
  intro i ib ki f
  obtain ⟨X,h⟩ := good.hull (sub_comp (o.transitive _ ib) (good.tr _ (tu _ bt))) qu qu
  have sub := h.2.1.2.1
  have cl := h.2.1.2.2.2.2
  obtain ⟨y,yk,inv⟩ := tab.recover good.tr read h.1 cl (sub _ jq) bt (sub _ bq) ib
  exact KP.mem_irrefl_d (ZF.modelsKP Z) i (h.fix_iff.mp f i ib
    (inv _ (sub_id _) h.1 cl (h.2.1.1 _ (ki _ yk))))

theoremₛ before_location (arc : Archive Z ω T A)
    (g : Level_d A V N D R F) (lim : M.IsLimitOrdinal β)
    (bv : M.MemberSubset β V) (free : ¬ Break_d (pairs Z) ω V D F β)
    (loc : Location_d (pairs Z) ω A β U L B W E s) : M.mem V U := by
  rcases arc.cmp g loc.1 with rfl|lt|lt
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := arc.unique g loc.1
    exact (free (loc.2.2.2.2.1.mono loc.2.2.2.1.1)).elim
  · exact lt
  have bounds : ReflectedBounds_d (pairs Z) ω D R F β V := by
    intro q fq qv z zb _ r req
    have rf : M.MemberSubset r F := by
      rcases req with a|⟨e,ef,_,pred⟩
      · exact fun x m => (a x m).elim
      exact (pred.earlier (arc.good g).ord ef).1.1
    obtain ⟨a,ab,za⟩ := lim.2.2 z zb
    obtain ⟨b,bb,sub,f⟩ := (no_break Z).mp free q fq qv a ab
    exact ⟨b,bb,sub _ za,bv _ bb,f.shrink rf (sub_id _)⟩
  exact (bounds.lower arc.hierarchy g lim.1 bv _ lt
    ⟨loc.2.1,L,B,W,E,loc.1,loc.2.2.2.2.1.mono loc.2.2.2.1.1⟩).elim

end InfinitaryCombinatorics.Jensen.Morass
