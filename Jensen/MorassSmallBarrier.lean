import MorassLocalEndpoints

/-! # A barrier for collapsed carriers

Suppose a collapse fixes κ and its range reaches a limit of small
layers β. Pull back a small layer above each b < β. Its local
injection fills the preimage of b, so that preimage is b itself.
Consequently any closed set with bounded trace below β collapses
strictly below β.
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

theoremₛ fix_visible_ordinal (c : Chart Z ω U L X P S j)
    (o : M.IsOrdinal t) (tx : M.mem t X) (sub : M.MemberSubset t X) :
    Rd_entry_d t t j := by
  have id' := fixes_transitive Z c.iso c.vt o.transitive sub
  obtain ⟨y,e⟩ := c.map tx
  have eq : y = t := Z.1.eq_of_same_members _ _ fun x => by
    constructor
    · intro xy
      obtain ⟨z,zt,zx⟩ := c.pre e xy
      exact c.val (id' _ zt) zx ▸ zt
    exact fun xt => (c.mem (id' _ xt) e).mp xt
  subst y
  exact e

theoremₛ SmallLimit_d.fixed (sm : SmallLimit_d (pairs Z) ω κ β)
    (l : Layer_d (pairs Z) ω τ U L) (cl : Floor_d (pairs Z) ω U X)
    (c : Chart Z ω U L X P S j) (wk : M.mem ω κ)
    (kx : M.mem κ X) (sub : M.MemberSubset κ X) (bp : M.MemberSubset β P) :
    FixedBy_d j β := by
  have kk := fix_visible_ordinal c (sm.2.1.mem sm.1) kx sub
  intro b bb
  obtain ⟨t,bt⟩ := c.back (bp _ bb)
  obtain ⟨a,ab,ba,sa⟩ := sm.2.2 b bb
  obtain ⟨d,db,ad,sd⟩ := sm.2.2 _ ab
  obtain ⟨e,eb,de,_⟩ := sm.2.2 _ db
  obtain ⟨α,f⟩ := c.back (bp _ ab)
  obtain ⟨γ,g⟩ := c.back (bp _ db)
  obtain ⟨ξ,h⟩ := c.back (bp _ eb)
  have ag := (c.mem f g).mpr ad
  have gx := (c.mem g h).mpr de
  have ka := (c.mem kk f).mpr sa.1
  have go := (c.ord g).mpr (sm.2.1.mem db)
  have xo := (c.ord h).mpr (sm.2.1.mem eb)
  have wg := go.transitive _ ((c.mem kk g).mpr sd.1) _ wk
  have lim := limit_preimage c.hw l cl c xo (xo.transitive _ gx _ wg)
    (c.src h) gx wg g sd.2.1
  obtain ⟨V,N,Y,ctx⟩ := visible_layer c.hw l cl c.sub (c.src g) wg lim
  have small := (ctx.small_iff l c wk ka ag kk f).mpr sa
  have full := small.fill ctx l c.sub ag (c.src f) kx sub ((c.mem bt f).mpr ba) (c.src bt)
  have ord := (c.ord bt).mpr (sm.2.1.mem bb)
  have eq := c.val (fix_visible_ordinal c ord (c.src bt) full) bt
  exact eq ▸ bt

theoremₛ SmallLimit_d.barrier (sm : SmallLimit_d (pairs Z) ω κ β)
    (l : Layer_d (pairs Z) ω τ U L) (cl : Floor_d (pairs Z) ω U X)
    (c : Chart Z ω U L X P S j) (wk : M.mem ω κ)
    (kx : M.mem κ X) (sub : M.MemberSubset κ X)
    (v : Layer_d (pairs Z) ω η P S) (bb : M.mem b β)
    (bound : ∀ x, M.mem x β → M.mem x X → M.mem x b) : M.mem η β := by
  apply Classical.byContradiction
  intro n
  have bp : M.MemberSubset β P := by
    have height := (v.stage c.hw).2.2.2
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) sm.2.1 (v.stage c.hw).1 with eq|be|eb
    · exact eq.symm ▸ height.sub
    · exact sub_comp ((v.stage c.hw).1.transitive _ be) height.sub
    exact (n eb).elim
  have bx := c.src (sm.fixed l cl c wk kx sub bp _ bb)
  exact KP.mem_irrefl_d (ZF.modelsKP Z) _ (bound _ bb bx)

end InfinitaryCombinatorics.Jensen.Morass
