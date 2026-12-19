import MorassSmallClub

/-! # Recognizing a limit of small layers after a projection

A successor below another visible ordinal cannot become a limit.
Its predecessor is computed by the union query on that higher
carrier. Thus limit heights in the source trace supply the visible
limit layers required for local elementarity.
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

open YesMetaZFC.SetTheory.Internal

theoremₛ visible_predecessor (hw : M.IsOmega ω)
    (l : Layer_d (pairs Z) ω τ U L) (cl : Floor_d (pairs Z) ω U X)
    (xu : M.MemberSubset X U) (go : M.IsOrdinal γ) (wg : M.mem ω γ)
    (gx : M.mem γ X) (tg : M.mem t γ) (tx : M.mem t X)
    (s : M.SuccessorOf t a) : M.mem a X := by
  obtain ⟨V,N,v⟩ := layer_ex Z go (go.transitive _ wg)
  have stage := v.stage hw
  have vx := index_carrier hw l v cl gx (xu _ gx)
  have gt := ((l.stage hw).2.2.2 _).mpr ⟨xu _ gx,go⟩
  have vu := v.mem l hw gt
  have tv := stage.2.2.2.sub _ tg
  have ofa := (go.mem tg).mem s.predecessor_mem
  have op : Rd_fun_d .union t t t a := by
    intro z
    refine ⟨fun m => ⟨a,s.predecessor_mem,m⟩,?_⟩
    rintro ⟨b,bt,zb⟩
    rcases (succ_iff Z s b).mp bt with ba|rfl
    · exact ofa.transitive _ ba _ zb
    exact zb
  let k : Fin 10 := 5
  obtain ⟨n,d,nv⟩ := stage.tag Z hw (k.val + 3)
  refine cl.eval hw (v.under vu) vx (cl.1 _ (num_mem_l Z.1 hw d)) tx tx
    ⟨nv,tv,tv,fun z => ?_⟩
  have av := v.tr hw _ tv _ s.predecessor_mem
  exact ⟨fun m => ⟨v.tr hw _ av _ m,(query_op Z k d).mpr ((op z).mp m)⟩,
    fun m => (op z).mpr ((query_op Z k d).mp m.2)⟩

theoremₛ limit_preimage (hw : M.IsOmega ω)
    (l : Layer_d (pairs Z) ω τ U L) (cl : Floor_d (pairs Z) ω U X)
    (c : Chart Z ω U L X P S j) (go : M.IsOrdinal γ) (wg : M.mem ω γ)
    (gx : M.mem γ X) (tg : M.mem t γ) (wt : M.mem ω t)
    (e : Rd_entry_d t x j) (lim : M.IsLimitOrdinal x) :
    M.IsLimitOrdinal t := by
  rcases ordinal_step Z (go.mem tg) ⟨ω,wt⟩ with ⟨a,at',s⟩|p
  · have ax := visible_predecessor hw l cl c.sub go wg gx tg (c.src e) s
    obtain ⟨y,k⟩ := c.map ax
    have yx := (c.mem k e).mp at'
    obtain ⟨z,zx,yz⟩ := lim.2.2 _ yx
    obtain ⟨b,bt,bz⟩ := c.pre e zx
    have ab := (c.mem k bz).mpr yz
    rcases (succ_iff Z s b).mp bt with ba|rfl
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) a
        (((go.mem tg).mem at').transitive _ ba _ ab)).elim
    exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ ab).elim
  exact p

theoremₛ SmallLimit_d.pull (sm : SmallLimit_d (pairs Z) ω i δ)
    (hw : M.IsOmega ω) (l : Layer_d (pairs Z) ω τ U L)
    (cl : Floor_d (pairs Z) ω U X) (c : Chart Z ω U L X P S j)
    (wk : M.mem ω κ) (ki : Rd_entry_d κ i j)
    (bo : M.IsOrdinal β) (tr : OrdinalTrace_d j P β δ) :
    SmallTrace_d (pairs Z) ω κ β X := by
  intro z zb zx
  obtain ⟨y,yd,zy⟩ := tr.forward c.iso zb zx
  obtain ⟨a,ad,ya,sa⟩ := sm.2.2 y yd
  obtain ⟨b,bd,ab,sb⟩ := sm.2.2 _ ad
  obtain ⟨d,dd,bd',_⟩ := sm.2.2 _ bd
  obtain ⟨α,aj,ax,e⟩ := tr.back c.iso ad
  obtain ⟨γ,gj,gx,f⟩ := tr.back c.iso bd
  obtain ⟨ξ,xj,xx,g⟩ := tr.back c.iso dd
  have ag := (c.mem e f).mpr ab
  have gx' := (c.mem f g).mpr bd'
  have ka := (c.mem ki e).mpr sa.1
  have kg := (c.mem ki f).mpr sb.1
  have wg := (bo.mem gj).transitive _ kg _ wk
  have lim := limit_preimage hw l cl c (bo.mem xj) ((bo.mem xj).transitive _ gx' _ wg)
    xx gx' wg f sb.2.1
  obtain ⟨V,N,Y,ctx⟩ := visible_layer hw l cl c.sub gx wg lim
  exact ⟨α,aj,ax,(c.mem zy e).mpr ya,(ctx.small_iff l c wk ka ag ki e).mpr sa⟩

end InfinitaryCombinatorics.Jensen.Morass
