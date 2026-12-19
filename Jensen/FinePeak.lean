import FineCaps

/-! # No jumps and no bounded final trace

At any limit of the steering process the union of the earlier fixed
points is fixed for the limiting cut. It is the least such ordinal
above the threshold. If the cut exhausts the schedule, that union
must therefore be β itself. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U B W s t r β p q i j a b c X Y x y e : M.Domain}

variable {Z : M.Models ZF}

theoremₛ singleton_ex (Z : M.Models ZF) (hw : M.IsOmega ω) (x : M.Domain) :
    ∃ T, Finite_d (pairs Z) ω T ∧ ∀ y, M.mem y T ↔ y = x := by
  obtainₛ E, empty := ⟪∅[M]⟫
  obtainₛ T, add := ⟪E ∪ {x}⟫
  exact ⟨T,ZF.finite_insert_l (pairs Z) Z hw
    (ZF.finite_empty_l (pairs Z) Z hw empty) add,fun y => (add y).trans
      ⟨fun h => h.resolve_left (empty y),Or.inr⟩⟩

theoremₛ Approach.point (H : Approach Z ω U B W s β p q b a)
    (peak : Peak_d U B W s β p q b a c) (rise : Rise_d U B W s p q a t)
    (h : Hull_d U B t c p p X) (xx : M.mem x X) :
    ∃ i, M.mem i a ∧ ∃ Y, Cap_d U B W s β p q b i Y ∧ M.mem x Y := by
  obtain ⟨T,fin,m⟩ := singleton_ex Z H.hw x
  obtain ⟨i,ia,Y,f,ty⟩ := H.capture peak rise h fin
    (fun z zt => ((m z).mp zt).symm ▸ xx)
  exact ⟨i,ia,Y,f,ty x ((m x).mpr rfl)⟩

theoremₛ Approach.fixed (H : Approach Z ω U B W s β p q b a)
    (peak : Peak_d U B W s β p q b a c) (rise : Rise_d U B W s p q a t) :
    M.MemberSubset b c ∧ Fix_d B t β p c := by
  obtain ⟨i,ia⟩ := H.al.2.1
  obtain ⟨x,r,u,f⟩ := H.atIndex ia
  have bc := sub_comp f.2.1 (peak.upper ia ⟨r,u,f⟩)
  obtain ⟨X,h⟩ := (H.toBasis.cut (rise.seg H.ord).1).hull
    (sub_comp (peak.ord H.bl.1).1 H.bu) H.pu H.pu
  refine ⟨bc,h.fix_iff.mpr ?_⟩
  intro z zb zx
  obtain ⟨j,ja,Y,k,zy⟩ := H.point peak rise h zx
  obtain ⟨y,v⟩ := H.atIndex ja
  exact peak.upper ja v z ((k.exact H.toCritical v).2 z zb zy)

theoremₛ Approach.continuous (H : Approach Z ω U B W s β p q b a)
    (v : Value_d U B W s β p q b a x) : Peak_d U B W s β p q b a x := by
  obtain ⟨c,pk⟩ := peak_ex Z H.bl.1 U B W s p q b a
  have cx : M.MemberSubset c x := by
    intro z zc
    obtain ⟨i,ia,y,w,zy⟩ := (pk z).mp zc
    exact w.mono H.toCritical v (H.al.1.transitive i ia) z zy
  obtain ⟨t,r,f⟩ := v
  obtain ⟨bc,fc⟩ := H.fixed pk r
  have cb := sub_lt Z (pk.ord H.bl.1).2 cx f.1 H.bl.1
  exact sub_eq Z cx (f.le Z H.bl.1 cb bc fc) ▸ pk

theoremₛ Approach.cofinal (H : Approach Z ω U B W s β p q b a)
    (wide : Rise_d U B W s p q a s) : Peak_d U B W s β p q b a β := by
  obtain ⟨c,pk⟩ := peak_ex Z H.bl.1 U B W s p q b a
  obtain ⟨cb,co⟩ := pk.ord H.bl.1
  obtain ⟨bc,fc⟩ := H.fixed pk wide
  have eq := sub_eq Z cb (sub_of_not_lt Z H.bl.1 co (fun h => H.th.1.2 c h bc fc))
  exact eq ▸ pk

/-- Cofinality in a limit cut can be tested strictly above any given
earlier cut. -/
theoremₛ Approach.past (H : Approach Z ω U B W s β p q b a)
    (wide : Rise_d U B W s p q a t) (old : Earlier_d W t r) :
    ∃ i, M.mem i a ∧ ∃ v, Rise_d U B W s p q i v ∧ Earlier_d W v r := by
  obtain ⟨e,et,er⟩ := old.2
  obtain ⟨i,ia,v,g,ev⟩ := H.toBasis.limit_reach H.al wide et
  have vt := g.mono H.ord wide (H.al.1.transitive _ ia)
  have cut := (g.seg H.ord).between (wide.seg H.ord).1 vt
  have rv := (old.1.compare (H.ord.sub (wide.seg H.ord).1) cut).resolve_right
    fun vr => er (vr e ev)
  exact ⟨i,ia,v,g,old.1.between vt rv,e,ev,er⟩

theoremₛ Approach.below (H : Approach Z ω U B W s β p q b a)
    (rise : Rise_d U B W s p q a t) (peak : Peak_d U B W s β p q b a c)
    (h : Hull_d U B t c p p X) (ia : M.mem i a) (k : Cap_d U B W s β p q b i Y) :
    M.MemberSubset Y X := by
  obtain ⟨r,y,g,f,hy⟩ := k
  exact hy.below h (g.mono H.ord rise (H.al.1.transitive _ ia))
    (sub_comp (peak.upper ia ⟨r,g,f⟩) h.2.1.1) h.2.1.2.1 h.2.1.2.1

end InfinitaryCombinatorics.Jensen.Fine
