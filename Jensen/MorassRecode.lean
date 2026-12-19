import MorassSelect

/-! # Bounding the row codes for internal recursion

Only entries indexed by earlier rows are observable. Restrict the
registry to those entries, each of which codes a subgraph of κ × κ.
This gives a single set of possible outputs for the whole recursion.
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

theoremₛ Row_d.recode (r : Row_d D h w A) (o : M.IsOrdinal h)
    (e : ∀ i, M.mem i h → ∀ f, Rd_entry_d i f B ↔ Rd_entry_d i f A) :
    Row_d D h w B := by
  refine ⟨r.1,r.2.1,r.2.2.1,?_,?_,?_,?_,?_⟩
  · exact fun _ ih _ _ c _ m => r.map ih c ((e _ ih _).mp m)
  · intro j jh u C c i ij
    have ih := o.transitive _ jh _ ij
    have t := r.triangle ij jh c
    constructor
    · intro f g a b
      obtain ⟨l,m,p⟩ := t.1 _ _ a ((e _ jh _).mp b)
      exact ⟨l,(e _ ih _).mpr m,p⟩
    intro l m
    obtain ⟨f,g,a,b,p⟩ := t.2 _ ((e _ ih _).mp m)
    exact ⟨f,g,a,(e _ jh _).mpr b,p⟩
  · intro i ih u C c s
    obtain ⟨f,g,a,b,m,n,l⟩ := r.fork s c
    exact ⟨f,g,(e _ ih _).mpr a,b,(e _ ih _).mpr m,n,fun _ p => l _ ((e _ ih _).mp p)⟩
  · intro lim i ih f g a b
    obtain ⟨k,kh,ik,_,_,_,_,_,c,m,n,t,p,q⟩ :=
      r.directed lim ih ((e _ ih _).mp a) ((e _ ih _).mp b)
    exact ⟨k,kh,ik,_,_,_,_,_,c,(e _ kh _).mpr m,n,t,p,q⟩
  intro i ih y yw
  obtain ⟨j,jh,_,_,m,n⟩ := r.cover ih yw
  exact ⟨j,jh,_,_,(e _ jh _).mpr m,n⟩

structure CodeSet (Z : M.Models ZF) (κ U : M.Domain) : Prop where
  ne : ∃ z, M.mem z U
  put : ∀ {D h w A}, Stage Z D h → M.mem h κ → NarrowLevels_d D h κ →
    Row_d D h w A → M.mem w κ →
    ∃ z, M.mem z U ∧ ∃ B, KPair_d M z w B ∧
      ∀ i, M.mem i h → ∀ f, Rd_entry_d i f B ↔ Rd_entry_d i f A

theoremₛ Base.codes (base : Base Z ω κ) : ∃ U, CodeSet Z κ U := by
  let I := pairs Z
  obtainₛ C, cart := ⟪κ × κ⟫ using I
  obtainₛ V, maps := ⟪𝒫(C)⟫
  obtainₛ W, pairs' := ⟪κ × V⟫ using I
  obtainₛ T, regs := ⟪𝒫(W)⟫
  obtainₛ U, codes := ⟪κ × T⟫ using I
  refine ⟨U,?_,?_⟩
  · obtain ⟨z,k⟩ := I.total ω W
    exact ⟨z,(codes _).mpr ⟨ω,base.wk,W,(regs _).mpr (sub_id _),k⟩⟩
  intro D h w A ctx hk width row wk
  obtainₛ B, cut := ⟪t ∈ W | ∃ i ∈ h, ∃ f, kpair_sat_l(t,i,f) ∧ rd_entry0_sat_l(i,f,A)⟫
  obtain ⟨z,k⟩ := I.total w B
  have bt := (regs B).mpr fun t m => ((cut t).mp m).1
  refine ⟨z,(codes _).mpr ⟨w,wk,B,bt,k⟩,B,k,?_⟩
  intro i ih f
  constructor
  · rintro ⟨t,a,m⟩
    obtain ⟨_,j,_,g,b,e⟩ := (cut t).mp m
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M a b
    exact e
  intro e
  obtain ⟨u,E,c⟩ := ctx.cell ih
  have uk := width _ ih _ _ c
  have fv : M.mem f V := by
    apply (maps f).mpr
    intro t m
    obtain ⟨x,xu,y,yw,p⟩ := (row.map ih c e).fn.1 _ m
    exact (cart t).mpr ⟨x,base.ord.transitive _ uk _ xu,y,base.ord.transitive _ wk _ yw,p⟩
  obtain ⟨t,l⟩ := I.total i f
  have tw := (pairs' t).mpr ⟨i,base.ord.transitive _ hk _ ih,f,fv,l⟩
  exact ⟨t,l,(cut t).mpr ⟨tw,i,ih,f,l,e⟩⟩

end InfinitaryCombinatorics.Jensen.Morass
