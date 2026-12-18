import RandomProjection
import SplittingUpper

/-! Find a later label in a refinement without assuming that internal naturals are standard. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomTree
open RandomCode CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal YesMetaZFC.SetTheory.Descriptive
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "aux" => Miller.Poset_d pairs w B R S
local_alias "order" => TreeFactor.TreeOrder_d (M := M) Laver.test w A T S
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "pool" => Pool_d pairs w S A B T D Q E J x k N I
local_alias "spaceD" => Arena_d pairs w A Q D
local_alias "playSeq" => Play pairs w S A T B R Q N I V o σ X H U p z
local_alias "fused" => Miller.Fusion M S H q

theoremₛ narrow (hw : M.IsOmega w) (m : aux) (trees : Trees M w S A T B)
    (hr : M.mem r A) (tr : M.mem t r) : ∃ d, M.mem d A ∧ Miller.Narrow_d M r t d := by
  rcases trees.kind with eq | pos
  · subst A
    exact Miller.cone Z hw m hr tr
  obtain_dep ⟨s,sr,ts,fork⟩ := ((m.2.1 r).mp (trees.sub r hr)).2.2 t tr
  obtain_dep ⟨d,hd,_,cut⟩ := Laver.restrict Z hw pos m hr sr fork
  have tr' := ((m.2.1 r).mp (trees.sub r hr)).1
  refine ⟨d,hd,fun y hy => ((cut y).mp hy).1,?_⟩
  intro y hy
  obtain ⟨yr,comp⟩ := (cut y).mp hy
  rcases comp with ys | sy
  · exact Miller.compare Z hw m (tr'.1 y yr) (tr'.1 t tr) (tr'.1 s sr) ys ts
  exact .inr (Miller.go ts sy)

theoremₛ contained (m : aux) (hr : M.mem r B) (hd : M.mem d B)
    (nar : ∀ y, M.mem y r → M.MemberSubset y v ∨ M.MemberSubset v y)
    (vd : M.mem v d) (slice : ∀ y, M.mem y r → M.MemberSubset v y → M.mem y d) :
    M.MemberSubset r d := by
  intro y hy
  rcases nar y hy with yv | vy
  · exact ((m.2.1 d).mp hd).1.2 v vd y (((m.2.1 r).mp hr).1.1 y hy) yv
  exact slice y hy vy

theoremₛ cone_below (hw : M.IsOmega w) (m : aux) (trees : Trees M w S A T B)
    (hr : M.mem r A) (hd : M.mem d A) (vr : M.mem v r)
    (slice : ∀ y, M.mem y r → M.MemberSubset v y → M.mem y d) :
    ∃ b, M.mem b A ∧ Miller.Narrow_d M r v b ∧ M.MemberSubset b d := by
  obtain_dep ⟨b,hb,nar⟩ := narrow Z hw m trees hr vr
  exact ⟨b,hb,nar,contained Z m (trees.sub b hb) (trees.sub d hd) nar.2
    (slice v vr (fun _ h => h)) (fun y hy => slice y (nar.1 y hy))⟩

/-- Whenever a front above level i is comparable to a node of that
level, its label refines that particular ancestor. -/
theoremₛ follows (hw : M.IsOmega w) (m : aux) (run : playSeq)
    (ij : M.mem i j) (il : ent i L H) (jk : ent j K H) (ta : ent t a L)
    (sb : ent s b K) (comp : M.MemberSubset s t ∨ M.MemberSubset t s) :
    M.MemberSubset t s ∧ M.MemberSubset b a := by
  obtain_dep ⟨u,d,ud,us,bd⟩ := (run.run.chain i j L K ij il jk).2 s b sb
  have fr := run.run.valid i L il
  have both : M.MemberSubset u t ∨ M.MemberSubset t u := by
    rcases comp with st | ts
    · exact .inl (Miller.go us st)
    exact Miller.compare Z hw m (Miller.nodes Z m fr ud) (Miller.nodes Z m fr ta)
      (Miller.nodes Z m (run.run.valid j K jk) sb) us ts
  rcases both with ut | tu
  · obtain ⟨rfl,rfl⟩ := fr.2 u d t a ud ta ut
    exact ⟨us,bd⟩
  obtain ⟨rfl,rfl⟩ := fr.2 t a u d ta ud tu
  exact ⟨us,bd⟩

/-- Inside any refinement we can reach a later label beyond a
specified node, at a successor stage after both requested levels. -/
theoremₛ beyond (hw : M.IsOmega w) (m : aux) (run : playSeq) (f : fused)
    (hr : M.mem r B) (rq : M.MemberSubset r q) (vr : M.mem v r)
    (hi : M.mem i w) (hj : M.mem j w) :
    ∃ n l K s b, M.SuccessorOf l n ∧ M.mem i l ∧ M.mem j l ∧ ent l K H ∧
      ent s b K ∧ M.mem s r ∧ M.MemberSubset v s := by
  obtain_dep ⟨_,a,L,t,d,al,td,vt⟩ := (f v).mp (rq v vr)
  obtain_dep ⟨c,hc,ic,jc⟩ := above_two Z hw hi hj
  obtain_dep ⟨n,hn,cn,an⟩ := above_two Z hw hc (run.run.seq.input_mem_of_pairMember al)
  obtain_dep ⟨l,succ,hl⟩ := hw.1.2 n hn
  have sub := ((hw.isOrdinal kp).mem hn).transitive c cn
  obtain_dep ⟨u,hu,nar⟩ := Miller.cone Z hw m hr vr
  obtain_dep ⟨K,s,b,lk,sb,su⟩ := Miller.meets Z hw m run.run f hu (Miller.go nar.1 rq) l hl
  refine ⟨n,l,K,s,b,succ,(succ i).mpr (.inl (sub i ic)),(succ j).mpr (.inl (sub j jc)),
    lk,sb,nar.1 s su,?_⟩
  rcases nar.2 s su with sv | vs
  · exact Miller.go vt (follows Z hw m run ((succ a).mpr (.inl an)) al lk td sb
      (.inl (Miller.go sv vt))).1
  exact vs

end RandomTree
end InfinitaryCombinatorics.CountableSupport
