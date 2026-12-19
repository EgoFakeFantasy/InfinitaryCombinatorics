import MorassTraceGap

/-! # Well-ordering the downward closure at arbitrary limit heights

For a nonempty test set A choose the least mark q bounding a member
of A. If some member is strictly below q, minimize the coordinates
that are visible at a stable row. Any smaller candidate would pull
back to a still smaller coordinate at that same row.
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

theoremₛ Closure_d.recurrent_line (c : Closure_d D h Q P)
    (ctx : Limit Z D h) (chain : Chain_d D h Q) (ord : OrderedMarks_d D Q)
    (stable : RecurrentMarks_d D h Q) : Line Z D h P := by
  have paths {p} (mp : M.mem p P) := ((c _).mp mp).1
  obtain ⟨q₀,m₀⟩ := chain.1
  refine ⟨ctx,⟨_,c.sub chain q₀ m₀⟩,paths,?_,fun {_ _} => c.linear chain ctx,?_⟩
  · intro p t mt hp pt
    obtain ⟨ht,r,mr,tr⟩ := (c _).mp mt
    exact (c _).mpr ⟨hp,r,mr,UnderPath_d.trans (.inr pt) tr ctx hp ht (chain.2.1 _ mr)⟩
  intro A sub ne
  obtainₛ B, read := ⟪q ∈ Q | ∃ p ∈ A, UnderPath_d(D,p,q)⟫
  have ex : ∃ q, M.mem q B := by
    obtain ⟨p,pa⟩ := ne
    obtain ⟨_,q,mq,u⟩ := (c _).mp (sub _ pa)
    exact ⟨q,(read q).mpr ⟨mq,p,pa,u⟩⟩
  obtain ⟨q,qb,min⟩ := ord B (fun t m => ((read t).mp m).1) ex
  obtain ⟨mq,p,pa,u⟩ := (read _).mp qb
  have hq := chain.2.1 _ mq
  have fresh {r} (ra : M.mem r A) (t) (mt : M.mem t Q) (tq : Below_d D t q)
      (rt : UnderPath_d D r t) : False := by
    have ht := chain.2.1 _ mt
    rcases min t ((read t).mpr ⟨mt,r,ra,rt⟩) with eq|qt
    · exact ht.ne tq Z eq.symm
    exact ctx.asymm hq ht qt tq
  by_cases strict : ∃ r, M.mem r A ∧ Below_d D r q
  · obtain ⟨r,ra,k,_,_,s⟩ := strict
    have hr := paths (sub _ ra)
    obtain ⟨i,ih,ki,a,d⟩ := stable q mq _ (hr.idx s.1)
    obtain ⟨x,ix⟩ := hr.get ih
    obtainₛ X, val := ⟪y ∈ a | ∃ t ∈ A, Ray_d(D,t,q,i,y,a)⟫
    have l := s.later ctx.toStage hr hq ki ix d.1
    obtain ⟨y,my,least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
      ⟨x,(val _).mpr ⟨l.lt,r,ra,l⟩⟩
    obtain ⟨_,t,ta,ty⟩ := (val y).mp my
    refine ⟨t,ta,?_⟩
    intro z za
    rcases c.linear chain ctx (sub _ ta) (sub _ za) with eq|tz|zt
    · exact .inl eq
    · exact .inr tz
    obtain ⟨m,ml,b⟩ := d.pull ctx chain hq (paths (sub _ ta)) (paths (sub _ za))
      ty zt (fresh za)
    exact (least m ((val m).mpr ⟨b.lt,z,za,b⟩) ml).elim
  have eq := u.resolve_right fun l => strict ⟨p,pa,l⟩
  subst p
  refine ⟨q,pa,?_⟩
  intro t ta
  rcases c.linear chain ctx (sub _ pa) (sub _ ta) with e|l|l
  · exact .inl e
  · exact .inr l
  exact (strict ⟨t,ta,l⟩).elim

theoremₛ Closure_d.stable_line (c : Closure_d D h Q P)
    (ctx : Limit Z D h) (chain : Chain_d D h Q) (ord : OrderedMarks_d D Q)
    (stable : StableMarks_d D h Q) : Line Z D h P :=
  c.recurrent_line ctx chain ord (stable.recurrent ctx chain)

end InfinitaryCombinatorics.Jensen.Morass
