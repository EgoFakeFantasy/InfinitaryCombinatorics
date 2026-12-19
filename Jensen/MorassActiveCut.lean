import MorassCutCapture

/-! # The instructions visible in a reflecting hull have no last member

The trace has no last ordinal by the empty request. Condense once
to apply the finiteness lemma of the square construction, then pull
a later instruction back through the synchronization.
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

theoremₛ ReflectedBounds_d.above (h : ReflectedBounds_d (pairs Z) ω B W s β X)
    (hw : M.IsOmega ω) (zb : M.mem z β) (zx : M.mem z X) :
    ∃ b, M.mem b β ∧ M.mem b X ∧ M.mem z b := by
  obtainₛ q, one := ⟪{z}⟫
  have fq := (tiny_single Z hw z).finite (fun x m => (one _).mp m)
  obtainₛ r, empty := ⟪∅[M]⟫
  obtain ⟨b,bb,zb',bx,_⟩ := h q fq (fun _ m => ((one _).mp m).symm ▸ zx)
    z zb zx r (.inl empty)
  exact ⟨b,bb,bx,zb'⟩

theoremₛ ReflectingHull_d.openCut (h : ReflectingHull_d (pairs Z) ω U B W s κ β p i X)
    (arc : Archive Z ω T A) (loc : Location_d (pairs Z) ω A β U L B W E s)
    (o : M.IsOrdinal β) (kb : M.mem κ β) (ik : M.mem i κ) (wi : M.mem ω i)
    (il : M.IsLimitOrdinal i) (std : Standard_d (pairs Z) ω U L B s κ p)
    (reach : Reach_d W s X r) : OpenCut W r := by
  obtain ⟨V,N,D,R,F,t,m,j,δ,l,_,tr,id',od,cc,_⟩ :=
    h.condense arc.hierarchy loc.1 loc.2.2.2.1 o kb ik il std
  have sy := cc.sy
  have dl : M.IsLimitOrdinal δ := by
    refine ⟨od,⟨i,id'⟩,?_⟩
    intro y yd
    obtain ⟨x,xb,xm,xy⟩ := tr.back sy.iso yd
    obtain ⟨b,bb,bm,xb'⟩ := h.2.2.2.above arc.hw xb xm
    obtain ⟨a,ad,ba⟩ := tr.forward sy.iso bb bm
    exact ⟨a,ad,(sy.iso.member _ _ _ _ xy ba).mp xb'⟩
  have ne : ∃ a, M.mem a t := Classical.byContradiction fun no =>
    arc.bottom_above_omega l.1 dl (od.transitive _ id' _ wi) l.2.1 l.2.2.1
      (fun e es => no ⟨e,es⟩) l.2.2.2.2.1
  obtain ⟨_,_,_,crit⟩ := l.select arc.hierarchy dl
  constructor
  · obtain ⟨a,m⟩ := ne
    obtain ⟨e,es,k⟩ := sy.pull _ m
    exact ⟨e,reach.hit es (k.left sy.iso)⟩
  intro e er
  obtain ⟨es,f,fs,on',ef⟩ := (reach e).mp er
  obtain ⟨a,at',fa⟩ := sy.push _ fs on'
  obtain ⟨b,bt,ab⟩ := crit.no_last l.2.2.2.2.2 at'
  obtain ⟨g,gs,gb⟩ := sy.pull _ bt
  have fg := (sy.cmp fs gs at' bt fa gb).mpr ab
  exact ⟨g,reach.hit gs (gb.left sy.iso),ef.elim (fun eq => eq.symm ▸ fg)
    (fun lt => sy.src.trans es fs gs lt fg)⟩

theoremₛ active_above (ord : Order W s) (reach : Reach_d W s X r)
    (op : OpenCut W r) (er : M.mem e r) :
    ∃ f, M.mem f s ∧ On_d f X ∧ Rd_entry_d e f W := by
  obtain ⟨g,gr,eg⟩ := op.higher e er
  obtain ⟨gs,f,fs,on',gf⟩ := (reach g).mp gr
  exact ⟨f,fs,on',gf.elim (fun eq => eq ▸ eg)
    (ord.trans ((reach.seg ord).1 _ er) gs fs eg)⟩

end InfinitaryCombinatorics.Jensen.Morass
