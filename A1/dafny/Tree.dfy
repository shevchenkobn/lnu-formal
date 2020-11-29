/**
 * Types & type members starting with lowercase letter are considered private.
 */

method Main() {
  var tree := Node( 
    Node(
      Null,
      1,
      Node(
        Null,
        10,
        // Node(
        //   Null,
        //   100,
        //   Null
        // )
        Null
      )
    ),
    // Null,
    0, 
    Node(
      // Node(
      //   Null,
      //   10,
      //   Null
      // ),
      Null,
      1, 
      Node(
        Node(
          Null,
          100,
          Null
        ),
        // Null,
        10,
        Node(
          Null,
          100,
          Null
        )
      )
    )
  );
  var sum := SumMaxDepthLeavesMethod(tree);
  // var sum := SumMaxDepthLeaves(tree);
  print "Size: ", Size(tree), "; MinDepth: ", MinDepth(tree), "; MaxDepth: ", MaxDepth(tree), "; SumMaxDepthLeaves: ", sum;
  assert MinDepth(tree) <= MaxDepth(tree);
}

function method MinDepth(tree: Tree): nat
  ensures MinDepth(tree) <= MaxDepth(tree)
  decreases tree
{
  if tree == Null
    then 0
    else
      var leftDepth := MinDepth(tree.left);
      var rightDepth := MinDepth(tree.right);
      (if (leftDepth != 0 && leftDepth <= rightDepth) then leftDepth else rightDepth) + 1
}

function method SumMaxDepthLeaves(tree: Tree): int
  // ensures tree == Null ==> SumMaxDepthLeaves(tree) == 0
  // ensures tree != Null && MaxDepth(tree.left) != MaxDepth(tree.right) ==> SumMaxDepthLeaves(tree) == Max(SumMaxDepthLeaves(tree.left), SumMaxDepthLeaves(tree.right))
  // ensures tree != Null && MaxDepth(tree.left) == MaxDepth(tree.right) ==> SumMaxDepthLeaves(tree) == (SumMaxDepthLeaves(tree.left) + SumMaxDepthLeaves(tree.right))
  decreases tree
{
  if tree == Null
    then 0
    else
      var leftDepth := MaxDepth(tree.left);
      var rightDepth := MaxDepth(tree.right);
      if leftDepth > rightDepth then SumMaxDepthLeaves(tree.left) else
      if leftDepth < rightDepth then SumMaxDepthLeaves(tree.right) else
      if leftDepth != 0 && rightDepth != 0 then SumMaxDepthLeaves(tree.left) + SumMaxDepthLeaves(tree.right)
      else tree.data
}

function method Max(a: int, b: int): int
  ensures (if a < b then b else a) == Max(a, b)
{
  if a < b then b else a
}

// method SumMaxDepthLeavesMethod(tree: Tree) returns (sum: int)
//   ensures sum == SumMaxDepthLeaves(tree)
// {
//   var maxDepth := MaxDepth(tree);
//   sum := 0;
//   if maxDepth == 0 {
//     return;
//   }
//   var stack: array<(Tree, Tree)> := new (Tree, Tree)[maxDepth];
//   var stackSize: nat := 1;
//   while stackSize > 0
//     decreases stackSize - 0
//   {
//     var last := stack[stackSize - 1];
//     var curr: Tree;
//     if (last.0 != Null) {
//       assert last.0 != Null;
//       curr := last.0;
//       stack[stackSize - 1] := (Null, last.1);
//     } else {
//       assert last.1 != Null;
//       curr := last.1;
//       stackSize := stackSize - 1;
//     }
//     assert curr != Null;

    
//     if (stackSize == maxDepth - 1) {
//       if curr.left == Null && curr.right == Null {
//         sum := sum + curr.data;
//       }
//     } else {
//       stack[stackSize] := (curr.left, curr.right);
//       stackSize := stackSize + 1;
//     }
//   }
//   return;
// }

method SumMaxDepthLeavesMethod(tree: Tree) returns (sum: int)
  // ensures tree == Null ==> sum == 0
  // ensures tree != Null && MaxDepth(tree.left) != MaxDepth(tree.right) ==> sum == Max(SumMaxDepthLeaves(tree.left), SumMaxDepthLeaves(tree.right))
  // ensures tree != Null && MaxDepth(tree.left) == MaxDepth(tree.right) ==> sum == (SumMaxDepthLeaves(tree.left) + SumMaxDepthLeaves(tree.right))
  ensures sum == SumMaxDepthLeaves(tree)
  decreases tree
{
  if tree == Null {
    return 0;
  }
  var leftDepth := MaxDepth(tree.left);
  var rightDepth := MaxDepth(tree.right);
  if leftDepth > rightDepth {
    var leftSum := SumMaxDepthLeaves(tree.left);
    return leftSum;
  }
  if leftDepth < rightDepth {
    var rightSum := SumMaxDepthLeaves(tree.right);
    return rightSum;
  }
  if leftDepth != 0 && rightDepth != 0 {
    var leftSum := SumMaxDepthLeaves(tree.left);
    var rightSum := SumMaxDepthLeaves(tree.right);
    return leftSum + rightSum;
  }
  return tree.data;
}

function method MaxDepth(tree: Tree): nat
  ensures MaxDepth(tree) <= Size(tree)
  decreases tree
{
  if tree == Null
    then 0
    else
      var leftDepth := MaxDepth(tree.left);
      var rightDepth := MaxDepth(tree.right);
      (if (leftDepth != 0 && leftDepth >= rightDepth) then leftDepth else rightDepth) + 1
}

function method Size(tree: Tree): nat 
  decreases tree
  ensures tree == Null ==> Size(tree) == 0
  ensures tree != Null ==> Size(tree) == 1 + Size(tree.left) + Size(tree.right)
{
  if tree == Null
    then 0
  else
    1 + Size(tree.left) + Size(tree.right)
}

datatype Tree = Null | Node(left: Tree, data: int, right: Tree)
