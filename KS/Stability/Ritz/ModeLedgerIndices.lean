import KS.Stability.Ritz.ModeLedger
namespace KS.Stability.RitzModeLedger
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The order and multiplicity of the full triangle agree with the physical
finite expansion before thresholding, including every discarded slot. -/
theorem exact_indices : entries.map (fun a => (a.n,a.k)) =
    (List.range 33).flatMap (fun n => (List.range (n+1)).map fun k => (n,k)) := by rfl

theorem indexed_sum {α : Type*} [AddMonoid α] (f : ℕ → ℕ → α) :
    (entries.map (fun a => f a.n a.k)).sum =
      ((List.range 33).map (fun n => ((List.range (n+1)).map (fun k => f n k)).sum)).sum := by
  have E := congrArg (fun xs : List (ℕ × ℕ) => (xs.map (fun p => f p.1 p.2)).sum) exact_indices
  have H (ns : List ℕ) :
      ((ns.flatMap (fun n => (List.range (n+1)).map fun k => (n,k))).map
        (fun p => f p.1 p.2)).sum =
      (ns.map (fun n => ((List.range (n+1)).map (fun k => f n k)).sum)).sum := by
    induction ns with
    | nil => rfl
    | cons n ns ih =>
      simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]
      simp [List.map_map,Function.comp_def]
  simpa [List.map_map,Function.comp_def] using E.trans (H (List.range 33))

end KS.Stability.RitzModeLedger