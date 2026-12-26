import StrongGuessExclusions
import YesMetaZFC.SetTheory.Card.Properties.SuccessorRegularity
import YesMetaZFC.SetTheory.Ideal.ClubIntersection

/-! # The cardinals of the internal square

Only the height θ is automatically regular. The index κ may be
singular, including in the small-product estimate below.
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


open InfinitaryCombinatorics.Jensen.Morass (Few_d smaller)

structure Context (Z : M.Models ZF) (ω κ θ : M.Domain) : Prop where
  choice : M.Models ZFC
  hw : M.IsOmega ω
  kc : M.IsCardinal (pairs Z) κ
  wk : M.mem ω κ
  ht : M.IsHartogsNumber (pairs Z) θ κ

namespace Context
variable (ctx : Context Z ω κ θ)
include ctx

theoremₛ inf : M.IsInfiniteCardinal (pairs Z) ω κ :=
  ⟨ctx.kc,ZF.exists_inclusionInjection Z (pairs Z) (ctx.kc.1.transitive _ ctx.wk)⟩

theoremₛ lim : M.IsLimitOrdinal κ :=
  ZF.infiniteCardinal_isLimitOrdinal Z (pairs Z) ctx.hw (ZF.omega_cardinal_l (pairs Z) Z ctx.hw) ctx.inf

theoremₛ kt : M.mem κ θ := (hartogs_successor Z ctx.kc ctx.ht).2.1

theoremₛ top : Morass.Base Z ω θ :=
  ⟨ctx.choice,ctx.hw,ctx.ht.1.transitive _ ctx.kt _ ctx.wk,
    ZFC.hartogs_regular_l (pairs Z) ctx.choice ctx.hw ctx.inf ctx.ht⟩

theoremₛ initial (m : M.mem i θ) : M.CardinalLessOrEqual (pairs Z) i κ :=
  (ctx.ht.2 i (ctx.ht.1.mem m)).mp m

theoremₛ product (a : Few_d (pairs Z) κ A) (b : Few_d (pairs Z) κ B)
    (p : M.IsCartesianProduct (pairs Z) P A B) : Few_d (pairs Z) κ P := by
  obtain ⟨_,ik,u⟩ := a
  obtain ⟨_,jk,v⟩ := b
  obtain ⟨_,mk,mi,ai,bi⟩ := ZF.common_cardinal_l (pairs Z) Z ctx.kc.1 ctx.wk ik jk
  exact ⟨_,mk,ZF.infinite_product_l (pairs Z) Z ctx.hw mi (smaller Z u ai) (smaller Z v bi) p⟩

theoremₛ inter (m : M.mem i θ) (f : M.IsSetFunctionFromTo (pairs Z) G i U)
    (clubs : ∀ j B, Rd_entry_d j B G → Oc_club_d θ B) :
    ∃ D, Oc_club_d θ D ∧ ∀ x, M.mem x D ↔ M.mem x θ ∧
      ∀ j B, Rd_entry_d j B G → M.mem x B :=
  oc_small_inter_club_l (pairs Z) Z ctx.hw ctx.top.wk ctx.top.reg m
    (fn0_of_function_l (ZF.modelsKP Z) f) clubs

end Context

/-- For the club-guessing use of the exclusion argument, the test
on stage i may ignore i. Here R just reads the chosen club at A. -/
theoremₛ club_tests (Z : M.Models ZF) (κ θ : M.Domain)
    (g : M.IsSetFunctionFromTo (pairs Z) G U W) :
    ∃ R, ∀ i A E, M.mem i κ → Rd_entry_d A E G → ∀ x,
      Keep_d R i A x ↔ M.mem x θ ∧ M.mem x E := by
  let I := pairs Z
  obtainₛ T, t := ⟪κ × U⟫ using I
  obtainₛ V, v := ⟪T × θ⟫ using I
  obtainₛ R, read := ⟪p ∈ V | ∃ q x i A E, kpair0_sat_l(p,q,x) ∧
    kpair0_sat_l(q,i,A) ∧ rd_entry0_sat_l(A,E,G) ∧ x ∈ E⟫
  refine ⟨R,?_⟩
  intro i A E ik e x
  constructor
  · rintro ⟨q,k,p,l,m⟩
    obtain ⟨pv,r,y,j,B,D,h,a,f,d⟩ := (read p).mp m
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M l h
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M k a
    obtain rfl := g.1.2 _ _ _ e f
    obtain ⟨_,_,_,b,w⟩ := (v _).mp pv
    exact ⟨(kpair_injective_l M w l).2 ▸ b,d⟩
  rintro ⟨xt,xe⟩
  obtain ⟨q,k⟩ := I.total i A
  obtain ⟨p,l⟩ := I.total q x
  have qt := (t q).mpr ⟨i,ik,A,g.input_mem_of_pairMember e,k⟩
  exact ⟨q,k,p,l,(read p).mpr ⟨(v p).mpr ⟨q,qt,x,xt,l⟩,q,x,i,A,E,l,k,e,xe⟩⟩

end InfinitaryCombinatorics.Jensen.StrongGuessing
