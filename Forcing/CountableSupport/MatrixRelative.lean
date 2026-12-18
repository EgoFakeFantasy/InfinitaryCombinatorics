import MatrixFilters

/-! Relative completeness between two intermediate extensions. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}

include Z in
/-- Pull the second generic back along the embedding between the
two prefix extensions. Directedness and local dense sets both use
incompatibility reflection, not just transfer of dense sets. -/
theoremₛ Relative.generic {L : Structure.{u}} (z : L.Models ZFC) (ι : M.Domain → L.Domain)
    (full : ∀ a y, L.mem y (ι a) ↔ ∃ p, M.mem p a ∧ ι p = y)
    {A T : L.Domain} {G : L.Domain → Prop}
    (pre : Preord_d M B R) (h : Relative ι B R A T) (gen : Generic_d L A T A G) :
    Generic_d M B R B (fun p => M.mem p B ∧ G (ι p)) := by
  have meet {X} (dense : Dense_set_d M B R B X) : ∃ p, M.mem p B ∧ G (ι p) ∧ M.mem p X := by
    obtain_dep ⟨y,hy,gy⟩ := meets_predense z gen (h.dense X dense)
    obtain ⟨p,hp,eq⟩ := (full X y).mp hy
    exact ⟨p,(dense.1 p hp).1,eq.symm ▸ gy,hp⟩
  have compatible {p q} (hp : M.mem p B) (gp : G (ι p)) (hq : M.mem q B) (gq : G (ι q)) :
      cmp B R B p q := by
    obtain_dep ⟨r,gr,rp,rq⟩ := gen.directed _ _ gp gq
    exact h.reflect p hp q hq ⟨r,⟨(gen.proper r gr).1,(gen.proper r gr).2,rp⟩,rq⟩
  have localMeet p (hp : M.mem p B) (gp : G (ι p)) X
      (hd : Dense_d M B R B (fun q => M.mem q X) p) :
      ∃ q, (M.mem q B ∧ G (ι q)) ∧ M.mem q X := by
    obtainₛ D,cut := ⟪r ∈ B | r ∈ X ∨ ¬ cmp_sat_l(B,R,B,r,p)⟫
    obtain_dep ⟨q,hq,gq,dq⟩ := meet (X := D) (by
      refine ⟨fun r hr => ⟨((cut r).mp hr).1,nz Z ((cut r).mp hr).1⟩,?_⟩
      intro r hr ne
      by_cases ok : cmp B R B r p
      · obtain_dep ⟨a,ar,ap⟩ := ok
        obtain_dep ⟨s,sa,sx⟩ := hd a ⟨ar.1,ar.2.1,ap⟩
        exact ⟨s,⟨sa.1,sa.2.1,pre.2 s a r sa.1 ar.1 hr sa.2.2 ar.2.2⟩,(cut s).mpr ⟨sa.1,.inl sx⟩⟩
      exact ⟨r,⟨hr,ne,pre.1 r hr⟩,(cut r).mpr ⟨hr,.inr ok⟩⟩)
    exact ⟨q,⟨hq,gq⟩,((cut q).mp dq).2.elim id (fun nc => (nc (compatible hq gq hp gp)).elim)⟩
  refine ⟨fun _ g => ⟨g.1,nz Z g.1⟩,?_,?_,?_,fun p g => localMeet p g.1 g.2⟩
  · obtain_dep ⟨p,hp,gp,_⟩ := meet (X := B) ⟨fun p hp => ⟨hp,nz Z hp⟩,
      fun p hp ne => ⟨p,⟨hp,ne,pre.1 p hp⟩,hp⟩⟩
    exact ⟨p,hp,gp⟩
  · exact fun p q gp hq pq =>
      ⟨hq,gen.upward _ _ gp.2 (h.mem q hq) (h.mono p gp.1 q hq pq)⟩
  intro p q gp gq
  obtainₛ D,cut := ⟪r ∈ B | entry_sat_l(r,p,R) ∧
    (entry_sat_l(r,q,R) ∨ ¬ cmp_sat_l(B,R,B,r,q))⟫
  obtain_dep ⟨r,gr,dr⟩ := localMeet p gp.1 gp.2 D (by
    intro x xp
    by_cases ok : cmp B R B x q
    · obtain_dep ⟨r,rx,rq⟩ := ok
      exact ⟨r,rx,(cut r).mpr ⟨rx.1,pre.2 r x p rx.1 xp.1 gp.1 rx.2.2 xp.2.2,.inl rq⟩⟩
    exact ⟨x,⟨xp.1,xp.2.1,pre.1 x xp.1⟩,(cut x).mpr ⟨xp.1,xp.2.2,.inr ok⟩⟩)
  obtain ⟨_,rp,alt⟩ := (cut r).mp dr
  exact ⟨r,gr,rp,alt.elim id (fun nc => (nc (compatible gr.1 gr.2 gq.1 gq.2)).elim)⟩

end Matrix
end InfinitaryCombinatorics.CountableSupport
